import os
from pathlib import Path
import select
import shlex
import shutil
import signal
import subprocess
import tempfile
import unittest


GUARD = Path(__file__).resolve().parents[1] / 'scripts/ar-lean-guard'


class LeanGuardTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.env = {k: v for k, v in os.environ.items()
                    if not k.startswith('AR_LEAN_') and k != 'LEAN_NUM_THREADS'}
        self.env.update(XDG_STATE_HOME=tmp.name, AR_LEAN_FORCE_FALLBACK='1')

    def guard(self, *args, code=0):
        result = subprocess.run([GUARD, *args], env=self.env, text=True,
                                capture_output=True, timeout=10)
        self.assertEqual(result.returncode, code, result.stderr)
        return result

    def test_dry_run(self):
        marker = self.root / 'never created'
        result = self.guard('--dry-run', '--', 'touch', marker)
        plan, command = result.stdout.splitlines()
        self.assertIn(f'lock_file={self.root}/autoresearcher/lean-heavy.lock', plan)
        self.assertIn('lock_wait=900 mode=fallback mem=14G timeout=15m LEAN_NUM_THREADS=2', plan)
        self.assertEqual(shlex.split(command)[-8:],
                         ['nice', '-n', '15', 'timeout', '--kill-after=30s', '15m', 'touch', str(marker)])
        self.assertFalse(marker.exists())
        self.assertFalse((self.root / 'autoresearcher').exists())

    def test_leanchecker(self):
        checker = self.root / 'leanchecker'
        checker.symlink_to(shutil.which('echo'))
        args = ('--', checker, '-v', 'A', 'B')
        self.assertIn('--allow-multi-module', self.guard(*args, code=2).stderr)
        self.assertEqual(self.guard('--allow-multi-module', *args).stdout, '-v A B\n')
        self.assertEqual(self.guard('--', checker, '-v', 'A').stdout, '-v A\n')
        self.guard('--dry-run', '--', 'leanchecker', '--', 'A', 'B', code=2)

    def test_flock_serializes(self):
        lock = self.root / 'shared lock'
        self.env['AR_LEAN_LOCK_FILE'] = str(lock)
        with subprocess.Popen([GUARD, '--', 'sh', '-c', 'echo ready; read -r release'],
                              env=self.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True) as first:
            self.assertTrue(select.select([first.stdout], [], [], 5)[0])
            self.assertEqual(first.stdout.readline(), 'ready\n')
            busy = self.guard('--lock-file', lock, '--lock-wait', '0', '--', 'true', code=1)
            self.assertIn('failed to acquire lock', busy.stderr)
            with subprocess.Popen([GUARD, '--lock-wait', '4', '--', 'true'], env=self.env,
                                  stderr=subprocess.PIPE) as second:
                try:
                    with self.assertRaises(subprocess.TimeoutExpired):
                        second.wait(timeout=0.2)
                finally:
                    first.communicate('release\n', timeout=3)
                self.assertEqual(first.returncode, 0)
                self.assertEqual(second.wait(timeout=5), 0)

    def test_signal_holds_lock_through_cleanup(self):
        for sig in (signal.SIGTERM, signal.SIGINT):
            with self.subTest(sig=sig), subprocess.Popen(
                    [GUARD, '--timeout', '5s', '--', 'sh', '-c',
                     f"trap 'echo stopping; read -r release; exit 0' {sig.name[3:]}; "
                     'echo ready; read -r request'], env=self.env, stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as proc:
                self.assertEqual(proc.stdout.readline(), 'ready\n')
                proc.send_signal(sig)
                self.assertTrue(select.select([proc.stdout], [], [], 2)[0])
                self.assertEqual(proc.stdout.readline(), 'stopping\n')
                busy = self.guard('--lock-wait', '0', '--', 'true', code=1)
                self.assertIn('failed to acquire lock', busy.stderr)
                proc.communicate('release\n', timeout=3)
                self.assertEqual(proc.returncode, 0)

    def test_timeout(self):
        self.guard('--timeout', '0.2s', '--', 'sleep', '30', code=124)
        self.guard('--timeout', '0s', '--', 'true', code=2)

    def test_fallback(self):
        self.assert_fallback()

    def assert_fallback(self):
        result = self.guard('--', 'sh', '-c', 'ulimit -v')
        self.assertIn('warning: fallback', result.stderr)
        if shutil.which('prlimit'):
            self.assertEqual(int(result.stdout), 14 * 1024**2)
        marker = self.root / 'blocked'
        denied = self.guard('--require-cgroup', '--', 'touch', marker, code=3)
        self.assertIn('cgroup', denied.stderr)
        self.assertFalse(marker.exists())

    def test_memory_units(self):
        for mem in ('0', '8E', '9223372036854775808', 'infinity'):
            self.guard('--mem', mem, '--dry-run', '--', 'true', code=2)
        if shutil.which('prlimit'):
            for mem in ('64M', '67108864'):
                plan = self.guard('--mem', mem, '--dry-run', '--', 'true').stdout
                self.assertIn('prlimit --as=67108864 -- nice', plan)

    def test_overrides(self):
        self.env.update(AR_LEAN_NUM_THREADS='4', AR_LEAN_NICE='10', AR_LEAN_TIMEOUT='1m',
                        AR_LEAN_MEM_MAX='2G', AR_LEAN_LOCK_WAIT_SEC='7')
        plan = self.guard('--dry-run', '--', 'true').stdout
        self.assertIn('lock_wait=7 mode=fallback mem=2G timeout=1m LEAN_NUM_THREADS=4', plan)
        self.assertIn('nice -n 10', plan)
        self.env['LEAN_NUM_THREADS'] = '3'
        self.assertEqual(self.guard('--', 'printenv', 'LEAN_NUM_THREADS').stdout, '3\n')

    def test_exit_code(self):
        self.guard('--', 'sh', '-c', 'exit 42', code=42)

    def test_live_systemd_scope(self):
        self.env.pop('AR_LEAN_FORCE_FALLBACK')
        probe = subprocess.run(['timeout', '--kill-after=1s', '5s', 'systemd-run',
                                '--user', '--scope', '-p', 'MemoryMax=64M',
                                '-p', 'MemorySwapMax=0', '--', 'true'], env=self.env,
                               capture_output=True, timeout=10)
        if probe.returncode:
            self.assert_fallback()
            return
        flags = ('--require-cgroup', '--mem', '64M', '--nice', '15')
        plan = self.guard(*flags, '--dry-run', '--', 'true').stdout
        self.assertIn('mode=systemd-scope', plan)
        self.assertIn('MemoryMax=64M -p MemorySwapMax=0 -- nice -n 15 timeout', plan)
        result = self.guard(*flags, '--', 'sh', '-c',
                            'cd /sys/fs/cgroup"$(cut -d: -f3 /proc/self/cgroup)" && '
                            'cat memory.max memory.swap.max && exit 42', code=42)
        self.assertEqual(result.stdout.splitlines(), [str(64 * 1024**2), '0'])
