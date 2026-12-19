// Linux: xvfb-run -a npm run tauri:smoke -- /path/to/extracted/usr/bin/ar-studio-desktop
// CI:    npm run tauri:smoke -- /path/to/bundled/client --staging
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { readFileSync, realpathSync } from 'node:fs'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { hash, pdfHash, pilotID, withPilot } from '../../scripts/pilot.mjs'

const [binary, mode] = process.argv.slice(2)
assert(binary && (!mode || mode === '--staging'), 'Expected packaged executable [--staging]')
const executable = realpathSync(binary)
const stages = ['window closed', 'Server Connect', 'set_server_config + health', 'owner login',
  'CSRF rejection', 'SSE open', 'CSRF write', 'audit SSE event', 'PDF header', 'PDF digest', 'logout',
  'Quasar GD Claim 1', 'Quasar GD Claim 3']

function probe({ url, login, password }, cert) {
  assert(url && login && password, 'A dedicated Studio staging URL and owner account are required')
  assert(url.startsWith('https://'), 'Staging must use HTTPS')
  const env = { ...process.env }
  for (const key of Object.keys(env)) if (key.startsWith('STUDIO_STAGING_')) delete env[key]
  if (cert) env.SSL_CERT_FILE = cert // trust just the scratch server, without disabling TLS verification
  const result = spawnSync(executable, ['--studio-smoke'], {
    env, stdio: ['pipe', 'ignore', 'inherit'], timeout: 70000, killSignal: 'SIGKILL',
    input: JSON.stringify({ url, login, password, run_id: pilotID, pdf_sha256: pdfHash, check_quasar: !mode }),
  })
  if (result.error) throw result.error
  // The native client returns this distinct receipt only after the WebView
  // passed every check and Rust read back the isolated persisted config.
  assert.equal(result.status, 42, `Packaged check failed: ${stages[result.status] ?? result.signal ?? 'launch'}`)
  console.log(`PASS packaged WebView: frameless header, window IPC, Settings, listbox, config, owner, CSRF 403/200, SSE audit, PDF ${pilotID} SHA-256 ${pdfHash}, logout 204/401`)
  if (!mode) console.log('PASS packaged WebView: Quasar GD Claims 1 and 3 · 12 KaTeX expressions, both display equations reachable')
}

if (mode === '--staging') {
  probe({ url: process.env.STUDIO_STAGING_URL, login: process.env.STUDIO_STAGING_LOGIN,
    password: process.env.STUDIO_STAGING_PASSWORD })
} else {
  // Reuse T3's binary build, private account provisioning, pilot tree digest
  // guards and cleanup. Its ephemeral self-signed server must be a leaf, not a CA.
  process.env.OPENSSL_CONF = fileURLToPath(new URL('./smoke-openssl.cnf', import.meta.url))
  await withPilot(async ({ url, accounts, runs }) => {
    assert.equal(hash(readFileSync(join(runs, pilotID, '06_paper/paper.pdf'))), pdfHash)
    probe({ url, ...accounts.owner }, join(runs, '..', 'tls.crt'))
  })
}
