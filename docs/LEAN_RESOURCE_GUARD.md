# Lean resource guard

Use the guard on `cloud-worker` for heavy host commands. Keep the sandboxed verifier for scientific evidence. The guard only protects commands launched through it.

```bash
scripts/ar-lean-guard --require-cgroup --dry-run -- leanchecker -v Candidate
scripts/ar-lean-guard --require-cgroup -- leanchecker -v Candidate
scripts/ar-lean-guard --require-cgroup --mem 6G --timeout 5m -- lean Solution.lean
```

Pass `leanchecker` directly, not inside a shell or `lake env`: only the direct basename triggers the module check. Run one module per invocation. A second non-flag argument is rejected (exit 2) unless you explicitly pass `--allow-multi-module` before `--`. Prefer separate runs even with a cgroup.

| Option | Environment | Default |
| --- | --- | --- |
| `--mem` | `AR_LEAN_MEM_MAX` | `14G` (integer bytes or binary K/M/G/T/P/E) |
| `--timeout` | `AR_LEAN_TIMEOUT` | `15m` |
| `--nice` | `AR_LEAN_NICE` | `15` (adjustment inside the scope) |
| `--lock-file` | `AR_LEAN_LOCK_FILE` | `${XDG_STATE_HOME:-$HOME/.local/state}/autoresearcher/lean-heavy.lock` |
| `--lock-wait` | `AR_LEAN_LOCK_WAIT_SEC` | `900` seconds |
| — | `AR_LEAN_NUM_THREADS` | `2` unless `LEAN_NUM_THREADS` is already set |

CLI values override environment defaults. Share the lock across worktrees; do not delete it while jobs run. A lock timeout exits 1. The execution timeout starts after acquisition, sends TERM, then KILL after 30 seconds. Normal command status passes through; timeout usually returns 124.

`--dry-run` probes the user scope and prints the plan without locking or running the target. The scope caps aggregate memory and sets `MemorySwapMax=0`. If the probe fails, `--require-cgroup` exits 3. Without it, fallback warns and uses nice and timeout, plus a per-process address-space limit where `prlimit` is available. This does **not** cap aggregate memory or swap. Reserve `AR_LEAN_FORCE_FALLBACK=1` for lightweight tests.
