# Autoresearcher Research Studio v2 — Operator & Cutover Runbook

> [!IMPORTANT]
> **Cutover Guard:** Do NOT modify or stop `ar-observer.service` on `:8447`, push/tag a public release, or expose a public HTTPS listener until the owner explicitly approves cutover.

## 1. Build Binaries & Embedded Web Assets

```bash
cd <WORKTREE_DIR>

# 1. Build shared React 19 / Vite bundle (consumed by both Go embed and Tauri v2)
(cd apps/studio && npm ci && npm test && npm run build)

# 2. Build pure-Go server + CLI binary (embeds apps/studio/dist)
go build -o bin/ar-studio ./cmd/ar-studio
sha256sum bin/ar-studio

# 3. Build Linux Tauri v2 desktop binary and high-UID-safe .deb package
(cd apps/studio && npm run tauri:build && npm run tauri:deb)
ls -lh apps/studio/src-tauri/target/packages/
```

## 2. User Provisioning (Zero CLI-Argv Password Leakage)

Passwords MUST be `12..256` bytes and supplied via `--password-stdin` or a `0600` `--password-file` (never via CLI flags):

```bash
mkdir -p ~/.local/state/ar-studio && chmod 0700 ~/.local/state/ar-studio

# Owner account
printf '%s\n' '<STRONG_OWNER_PASSWORD>' | ./bin/ar-studio user add \
  --db ~/.local/state/ar-studio/studio.db \
  --login <OWNER_LOGIN> --role owner --password-stdin

# Scientific advisor account
printf '%s\n' '<STRONG_ADVISOR_PASSWORD>' | ./bin/ar-studio user add \
  --db ~/.local/state/ar-studio/studio.db \
  --login <ADVISOR_LOGIN> --role advisor --password-stdin

# List / rotate / disable
./bin/ar-studio user list --db ~/.local/state/ar-studio/studio.db
```

## 3. Staging Verification (Isolated from `:8447` and Live Pilot)

- **Phase 6A (Read-Only Real Pilot Check):**
  ```bash
  ./bin/ar-studio serve \
    --runs-dir <PILOT_RUNS_DIR> \
    --db /tmp/ar-studio-ro/studio.db \
    --addr 127.0.0.1:18451 \
    --runner readonly --read-only-runs --insecure-dev-cookie
  ```
- **Phase 6B (Writable Staging Copy + Local TLS):**
  ```bash
  ./bin/ar-studio serve \
    --runs-dir /tmp/ar-studio-staging-runs \
    --db /tmp/ar-studio-staging/studio.db \
    --addr 127.0.0.1:18450 \
    --tls-cert /tmp/ar-studio-staging/cert.pem \
    --tls-key /tmp/ar-studio-staging/key.pem \
    --runner readonly --allow-hint-writes
  ```

## 4. Production HTTPS Cutover Checklist (Owner Sign-Off Required)

1. Provision TLS certificate (`--tls-cert` / `--tls-key`, TLS 1.2+, HSTS enabled automatically) OR run behind a loopback TLS reverse proxy (`--addr 127.0.0.1:8447 --trust-proxy-loopback`, NEVER `--insecure-dev-cookie` in systemd!).
2. Pass `--clearance-policy <path>` (and optionally `--lean-root`, `--telemetry-db`, `--paper-cmd`) when enabling `--runner local` or `--runner herdr`.
3. Verify `GET /api/health`, `POST /api/auth/login` as `owner` and `advisor`, RBAC `403` on advisor calling owner routes, Hard Red Stop `403` on `/api/runs/:id/actions/publish`, SSE `/api/events`, and PDF SHA-256 header `X-Artifact-SHA256`.
4. **Rollback:** `systemctl --user stop ar-studio.service && systemctl --user start ar-observer.service` (historical `apps/observer/` and `ar-observer.service` remain untouched on disk).

## 5. 3-OS Native Desktop Release CI

Trigger `.github/workflows/studio-release.yml` via `workflow_dispatch` (or owner-approved `studio-v*` tag). The workflow builds Linux (`.deb`, `.AppImage`), Windows (`.msi`, `.exe`), and macOS (`.dmg`, `.app`) artifacts with `SHA256SUMS` and uploads them as CI artifacts only (zero auto-publication). Before distributing Windows/macOS installers, run the matching packaged client smoke check (`apps/studio/src-tauri/scripts/smoke.mjs`) against a staging HTTPS server.
