import ast
import os
from pathlib import Path
import re
import select
import shlex
import shutil
import signal
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from engine import lean_verifier
from verification.gates import verify_claim


ROOT = Path(__file__).resolve().parents[1]
GUARD = ROOT / 'scripts/ar-lean-guard'


class LeanGuardTests(unittest.TestCase):
    def setUp(self):
        # The rootless CI gate mounts /tmp noexec and GOTMPDIR exec.
        tmp = tempfile.TemporaryDirectory(dir=os.environ.get('GOTMPDIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.env = {k: v for k, v in os.environ.items()
                    if not k.startswith('AR_LEAN_') and k != 'LEAN_NUM_THREADS'}
        self.env.update(XDG_STATE_HOME=tmp.name, AR_LEAN_FORCE_FALLBACK='1')
        self.checker = self.root / 'leanchecker'
        self.checker.symlink_to(shutil.which('echo'))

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
        args = ('--', self.checker, '-v', 'A', 'B')
        self.assertIn('--allow-multi-module', self.guard(*args, code=2).stderr)
        self.assertEqual(self.guard('--allow-multi-module', *args).stdout, '-v A B\n')
        self.assertEqual(self.guard('--', self.checker, '-v', 'A').stdout, '-v A\n')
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
            # A different outer lock must not authorize reentry on this one.
            self.guard('--lock-file', self.root / 'other', '--', GUARD,
                       '--lock-file', lock, '--lock-wait', '0', '--', 'true', code=1)
            with subprocess.Popen([GUARD, '--lock-wait', '4', '--', 'true'], env=self.env,
                                  stderr=subprocess.PIPE) as second:
                try:
                    with self.assertRaises(subprocess.TimeoutExpired):
                        second.wait(timeout=0.2)
                finally:
                    first.communicate('release\n', timeout=3)
                self.assertEqual(first.returncode, 0)
                self.assertEqual(second.wait(timeout=5), 0)

    def test_nested_fallback_reuses_canonical_lock(self):
        lock = self.root / 'shared lock'
        alias = self.root / 'alias'
        alias.symlink_to(self.root, target_is_directory=True)
        nested = ('--lock-file', alias / lock.name, '--', GUARD,
                  '--lock-file', lock, '--lock-wait', '0')
        result = self.guard(*nested, '--', 'printenv', 'AR_LEAN_GUARD_LOCK_PATH')
        self.assertEqual(result.stdout.strip(), str(lock.resolve()))
        self.guard(*nested, '--timeout', '0.1s', '--', 'sleep', '10', code=124)
        self.guard(*nested, '--require-cgroup', '--', 'true', code=3)
        self.assertIn('multi-module', self.guard(
            *nested, '--', self.checker, 'A', 'B', code=2).stderr)

    def test_nested_required_scope_is_entered_only_once(self):
        self.env.pop('AR_LEAN_FORCE_FALLBACK')
        self.env['PATH'] = f"{self.root}:{self.env['PATH']}"
        launcher = self.root / 'systemd-run'
        launcher.write_text('''#!/bin/sh
set -eu
echo "$*" >> "$XDG_STATE_HOME/scopes"
while [ "$1" != -- ]; do shift; done
shift
exec "$@"
''')
        launcher.chmod(0o700)
        nested = ('--require-cgroup', '--', GUARD, '--require-cgroup', '--lock-wait', '0', '--')
        result = self.guard(*nested, 'printenv', 'AR_LEAN_GUARD_IN_SCOPE')
        self.assertEqual(result.stdout, '1\n')
        scopes = (self.root / 'scopes').read_text().splitlines()
        self.assertEqual(len(scopes), 2)  # Outer probe and scope, no inner probe or scope.
        self.assertIn('MemoryMax=64M', scopes[0])
        self.assertIn('MemoryMax=14G', scopes[1])
        self.assertEqual(self.guard(*nested, self.checker, 'A').stdout, 'A\n')
        self.assertIn('multi-module', self.guard(*nested, self.checker, 'A', 'B', code=2).stderr)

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
        result = self.guard(*flags, '--', GUARD, '--require-cgroup', '--lock-wait', '0',
                            '--', 'sh', '-c',
                            'cd /sys/fs/cgroup"$(cut -d: -f3 /proc/self/cgroup)" && '
                            'cat memory.max memory.swap.max && exit 42', code=42)
        self.assertEqual(result.stdout.splitlines(), [str(64 * 1024**2), '0'])


class LeanGuardWiringTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.environ.get('GOTMPDIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        bin_dir = self.root / '.elan/bin'
        bin_dir.mkdir(parents=True)
        self.lake = bin_dir / 'lake'
        guard = self.root / 'fake guard'
        self.log = self.root / 'guard.args'
        self.enterContext(patch.dict(os.environ, {
            'HOME': tmp.name, 'ELAN_HOME': str(bin_dir.parent), 'PATH': f'{bin_dir}:/usr/bin:/bin',
            'AR_LEAN_GUARD_BIN': os.path.relpath(guard), 'ARO_CLAIM_SECRET_CANARY': 'must-not-pass',
            'XDG_STATE_HOME': tmp.name, 'USER': 'worker', 'XDG_RUNTIME_DIR': tmp.name,
            'DBUS_SESSION_BUS_ADDRESS': 'unix:path=/nonexistent',
        }, clear=True))
        guard.write_text('''#!/bin/sh
set -eu
printf '%s\\n' "$@" >> "$HOME/guard.args"
if [ "$1" = --lock-wait ]; then shift 2; fi
if [ "$1" = --timeout ]; then shift 2; fi
[ "$1" = -- ] || exit 90
shift
export GUARDED=yes
exec "$@"
''')
        self.lake.write_text(r'''#!/bin/sh
set -eu
[ "$GUARDED" = yes ] || exit 91
if [ "$1" = --offline ]; then
    [ -z "${ARO_CLAIM_SECRET_CANARY+x}${AR_LEAN_GUARD_BIN+x}" ] || exit 92
    [ "$XDG_STATE_HOME:$USER:$XDG_RUNTIME_DIR:$DBUS_SESSION_BUS_ADDRESS" = \
      "$HOME:worker:$HOME:unix:path=/nonexistent" ] || exit 93
    shift
fi
case "$1" in
    build) echo building; echo diagnostic >&2; exit "${BUILD_STATUS:-0}" ;;
    env) [ "$2 $3" = 'lean --stdin' ]
         sed -n 's/^  logInfo "\(.*\)"$/\1/p'
         echo audited >&2; exit "${AUDIT_STATUS:-0}" ;;
    *) exit 94 ;;
esac
''')
        guard.chmod(0o700)
        self.lake.chmod(0o700)

    def test_axioms_guards_build_and_stdin(self):
        script = GUARD.with_name('verify_lean_axioms.sh')
        with patch.dict(os.environ, AR_LEAN_GUARD_BIN='./fake guard'):
            result = subprocess.run([script], cwd=self.root, capture_output=True, text=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stderr, 'audited\n')
        self.assertEqual(len(result.stdout.splitlines()), 4)
        args = self.log.read_text().splitlines()
        self.assertEqual(args[:3], ['--', 'lake', 'build'])
        self.assertEqual(args[-6:], ['AroProofs.Inventory', '--', 'lake', 'env', 'lean', '--stdin'])
        for var, code, err in [('BUILD_STATUS', 1, 'building\ndiagnostic\n'),
                               ('AUDIT_STATUS', 42, 'audited\n')]:
            with self.subTest(var=var), patch.dict(os.environ, {var: '42'}):
                result = subprocess.run([script], capture_output=True, text=True, timeout=10)
                self.assertEqual((result.returncode, result.stderr), (code, err))

    def test_claim_guard_timeout_and_scrubbed_env(self):
        with patch.object(verify_claim, '_run_bounded_subprocess',
                          wraps=verify_claim._run_bounded_subprocess) as run:
            proc = verify_claim._run_lake_build(self.root, ('One', 'Two'))
        self.assertEqual((proc.stdout, proc.stderr), ('building\n', 'diagnostic\n'))
        self.assertEqual(run.call_args.kwargs['timeout'], verify_claim.LEAN_TIMEOUT_SEC + 120 + 40)
        self.assertEqual(self.log.read_text().splitlines(), [
            '--lock-wait', '120', '--timeout', f'{verify_claim.LEAN_TIMEOUT_SEC}s', '--',
            'lake', '--offline', 'build', '--no-ansi', 'One', 'Two',
        ])

    def test_claim_guards_live_and_fresh_kernel(self):
        lean = self.lake.with_name('lean')
        lean.write_text('''#!/bin/sh
set -eu
[ "$GUARDED:$LEAN_PATH" = yes:lib ]
[ -z "${ARO_CLAIM_SECRET_CANARY+x}${AR_LEAN_GUARD_BIN+x}" ]
[ "$AR_LEAN_GUARD_LOCK_PATH:$AR_LEAN_GUARD_IN_SCOPE" = "$HOME/shared:1" ]
''')
        lean.chmod(0o700)
        os.environ.update(AR_LEAN_GUARD_LOCK_PATH=str(self.root / 'shared'), AR_LEAN_GUARD_IN_SCOPE='1')
        live = verify_claim._run_live_lean_file(self.root, 'Example.lean', lean_path='lib')
        self.assertEqual(live.returncode, 0, live.stderr)
        with patch.object(verify_claim, 'UNIFIED_COMPILE_ORDER', ('Example.lean',)), \
                patch.object(verify_claim, '_build_lean_path', return_value='lib'), \
                patch.object(verify_claim, 'audit_axiom_output', return_value=[]):
            verify_claim.compile_and_audit_lean(self.root, fresh=True, compile_controls=False)
        prefix = ['--lock-wait', '120', '--timeout', f'{verify_claim.LEAN_TIMEOUT_SEC}s', '--',
                  'lean', f'--root={self.root}']
        args = self.log.read_text().splitlines()
        self.assertEqual(args[:-2], [*prefix, str(self.root / 'Example.lean'), *prefix, '-o'])
        self.assertTrue(args[-2].endswith('/Example.olean'))
        self.assertEqual(args[-1], str(self.root / 'Example.lean'))

    def test_guard_failure_is_not_a_negative_control_rejection(self):
        check = verify_claim._check_negative_control
        error = 'C5.lean:6:3: error: Type mismatch\n'
        check('C5.lean', subprocess.CompletedProcess([], 1, error, ''))
        for code, out in [(1, 'ar-lean-guard: failed to acquire lock'), (124, error)]:
            with self.subTest(code=code), self.assertRaises(verify_claim.GateError):
                check('C5.lean', subprocess.CompletedProcess([], code, out, ''))

    def test_claim_default_guard_without_session_bus(self):
        for key in ('AR_LEAN_GUARD_BIN', 'XDG_STATE_HOME', 'DBUS_SESSION_BUS_ADDRESS',
                    'XDG_RUNTIME_DIR', 'USER'):
            del os.environ[key]
        self.lake.write_text('#!/bin/sh\necho "threads=$LEAN_NUM_THREADS" >&2\nexit 42\n')
        with self.assertRaises(verify_claim.GateError) as failure:
            verify_claim._run_lake_build(self.root, ('Example',))
        self.assertIn('exit 42', str(failure.exception))
        self.assertIn('threads=2', str(failure.exception))
        self.assertTrue((self.root / '.local/state/autoresearcher/lean-heavy.lock').is_file())

    def test_engine_guards_compile_and_stdin_audit(self):
        lean = self.lake.with_name('lean')
        lean.write_text('''#!/bin/sh
set -eu
[ "$GUARDED:$LEAN_PATH" = "yes:$HOME" ]
if [ "$1" = --stdin ]; then
    grep -q 'collectAxioms'
    echo 'SYNTHESIZED_THEOREMS_OK: 1'
else
    [ "$2" = -o ]
    touch "$3"
fi
''')
        lean.chmod(0o700)
        src = self.root / 'Example.lean'
        src.touch()
        kwargs = dict(lean_dir=self.root, stage_dir=self.root, module_name='Example')
        with patch.object(lean_verifier, 'resolve_lean_toolchain',
                          return_value=(str(self.lake), str(lean), '')):
            compiled = lean_verifier.compile_synthesized_module(
                **kwargs, source_file=src, skip_repo_build=True)
            self.assertEqual(compiled[0], 0, compiled)
            audited = lean_verifier.audit_synthesized_axioms(**kwargs)
            self.assertEqual(audited[0], 0, audited)
        prefix = ['--lock-wait', '120', '--timeout', f'{lean_verifier.LEAN_TIMEOUT_SEC}s',
                  '--', str(lean)]
        self.assertEqual(self.log.read_text().splitlines(), [
            *prefix, f'--root={self.root}', '-o', str(src.with_suffix('.olean')), str(src),
            *prefix, '--stdin',
        ])

    def test_engine_guards_resolved_lake_and_propagates_build_failure(self):
        src = self.root / 'Example.lean'
        src.touch()
        with patch.dict(os.environ, BUILD_STATUS='42'):
            result = lean_verifier.compile_synthesized_module(
                lean_dir=self.root, stage_dir=self.root, module_name='Example',
                source_file=src, build_target='Example',
            )
        self.assertEqual(result, (42, 'building\n', 'diagnostic\n'))
        self.assertEqual(self.log.read_text().splitlines(), [
            '--lock-wait', '120', '--timeout', f'{lean_verifier.LEAN_TIMEOUT_SEC}s', '--',
            str(self.lake), 'build', 'Example',
        ])


def _command_sources(path, source):
    if path.suffix == '.py' or (source.startswith('#!') and 'python' in source.splitlines()[0]):
        # Check argv literals even if assigned before use or passed via a local wrapper.
        for node in ast.walk(ast.parse(source, filename=str(path))):
            if isinstance(node, (ast.List, ast.Tuple)):
                yield node.lineno, ast.unparse(node)
            elif isinstance(node, (ast.Assign, ast.AnnAssign)) and isinstance(
                    node.value, (ast.Constant, ast.JoinedStr)):
                yield node.lineno, ast.unparse(node.value)
            elif isinstance(node, ast.Call):
                name = getattr(node.func, 'attr', getattr(node.func, 'id', ''))
                if name in ('run', 'Popen', 'call', 'check_call', 'check_output', 'system', 'popen',
                            'getoutput', 'getstatusoutput', 'create_subprocess_shell',
                            'create_subprocess_exec', '_run_bounded_subprocess'):
                    args = node.args + [kw.value for kw in node.keywords if kw.arg in ('args', 'cmd')]
                    yield node.lineno, ' '.join(map(ast.unparse, args))
    else:
        for lineno, line in enumerate(source.replace('\\\n', ' ').splitlines(), 1):
            if not line.lstrip().startswith('#'):
                yield lineno, line


_HEAVY = re.compile(
    r'(?<![\w.-])(?:leanchecker(?:_bin|_path)?|lake(?:_bin|_path)? '
    r'(?:(?:-d|--dir) \S+ |[-*][^ ;|&]+ )*(?:build|env (?:\S*/)?lean(?:_bin|_path)?))\b', re.I)
_GUARDED = re.compile(
    r'(?<![\w.-])(?:ar-lean-guard|lean_guard|AR_LEAN_GUARD_BIN) '
    r'(?:--(?:mem|timeout|nice|lock-file|lock-wait) [^ ;|&]+ '
    r'|--(?:allow-multi-module|require-cgroup|dry-run) )*-- (?:[^ ;|&]*/)?$')


def _unguarded_lines(path, source):
    for lineno, command in _command_sources(path, source):
        # Normalize quoted shell words, variable references and Python argv separators.
        words = re.sub(r'''\bf(?=['"])|['"`${}]''', '', command)
        words = re.sub(r'[\s,\[\]()]+', ' ', words)
        for match in _HEAVY.finditer(words):
            if not _GUARDED.search(words[:match.start()]):
                yield lineno


class LeanGuardStaticTests(unittest.TestCase):
    def test_detector_accepts_guard_options(self):
        for source in [
            'scripts/ar-lean-guard --require-cgroup -- lake build',
            '"$lean_guard" --lock-wait 120 --timeout 300s -- lake --offline build Foo',
            '"$AR_LEAN_GUARD_BIN" --mem 6G --nice 12 --lock-file /tmp/lock '
            '--allow-multi-module --dry-run --require-cgroup -- /bin/leanchecker A B',
        ]:
            with self.subTest(source=source):
                self.assertFalse(list(_unguarded_lines(Path('x.sh'), source)))

    def test_detector_rejects_bypasses(self):
        for path, source in [
            ('x.py', 'subprocess.run([lake_bin, "build", *targets])'),
            ('x.py', 'cmd = ["lake",\n "--offline", "build"]\nrun(cmd)'),
            ('x.py', 'Popen(("/bin/lake", "env", "lean", "--stdin"))'),
            ('x.py', 'os.system("leanchecker Mod")'),
            ('x.py', 'cmd = f"lake build {target}"\nsubprocess.call(cmd, shell=True)'),
            ('x.py', 'subprocess.run([lean_guard, "lake", "build"])'),
            ('x.sh', 'if ! lake \\\n --offline build Foo; then exit 1; fi'),
            ('x.sh', '"$lean_guard" -- lake build A && lake env lean --stdin'),
            ('tool', 'exec "$HOME/bin/leanchecker" Foo'),
        ]:
            with self.subTest(source=source):
                self.assertTrue(list(_unguarded_lines(Path(path), source)))

    def test_no_unguarded_lean_commands(self):
        violations = set()
        for tree in ('scripts', 'engine', 'verification'):
            for parent, dirs, files in os.walk(ROOT / tree, onerror=self.fail):
                dirs[:] = [d for d in dirs if d not in ('tests', 'test', '.lake', '__pycache__')]
                for name in files:
                    path = Path(parent) / name
                    if path == GUARD or name.startswith('test_') or name.endswith('_test.py'):
                        continue
                    if path.suffix not in ('', '.py', '.sh', '.bash', '.cjs', '.js', '.mjs'):
                        continue
                    for line in _unguarded_lines(path, path.read_text(encoding='utf-8')):
                        violations.add(f'{path.relative_to(ROOT)}:{line}')
        self.assertFalse(violations, f'Use scripts/ar-lean-guard -- before Lean: {sorted(violations)}')
