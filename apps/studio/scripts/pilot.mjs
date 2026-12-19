import assert from 'node:assert/strict'
import { execFileSync, spawn } from 'node:child_process'
import { createHash, randomBytes, X509Certificate } from 'node:crypto'
import { once } from 'node:events'
import { cpSync, existsSync, mkdtempSync, readFileSync, readdirSync, realpathSync, rmSync } from 'node:fs'
import { createServer } from 'node:net'
import { homedir, tmpdir } from 'node:os'
import { join } from 'node:path'
import { setTimeout as pause } from 'node:timers/promises'
import { fileURLToPath } from 'node:url'
import { request } from 'playwright-core'

export const pilotID = '2026-12-bsu-t1-noisy-adr'
export const target = 'Solution.noisy_adr_obstruction_and_chamber_lp'
export const pdfHash = '417283ad9f8bc0214f1f27cae0bd7b8ab63a86750787df45e48421cf15b668cb'
export const leak = /\b(?:herdr|bb|ssh|cloud-worker|cloud-hub|hc-space|session_id|worker_template|sandbox_backend|vm_(?:id|name|host|ip|address))\b|\/home\//i
export const hash = bytes => createHash('sha256').update(bytes).digest('hex')
const repo = fileURLToPath(new URL('../../../', import.meta.url))

function treeHash(dir) {
  const records = readdirSync(dir, { withFileTypes: true }).map(entry => {
    const file = join(dir, entry.name)
    assert(entry.isFile() || entry.isDirectory(), 'The pilot must contain only files and directories')
    return [entry.name, entry.isDirectory() ? treeHash(file) : hash(readFileSync(file))]
  })
  return hash(JSON.stringify(records.sort(([a], [b]) => a.localeCompare(b))))
}
async function freePort() {
  const listener = createServer().listen(0, '127.0.0.1')
  await once(listener, 'listening')
  const { port } = listener.address()
  await new Promise(resolve => listener.close(resolve))
  assert(![8447, 18450].includes(port))
  return port
}
function certificate(root) {
  const key = join(root, 'tls.key')
  const cert = join(root, 'tls.crt')
  execFileSync('openssl', ['req', '-x509', '-newkey', 'rsa:2048', '-nodes', '-days', '1', '-subj', '/CN=127.0.0.1',
    '-addext', 'subjectAltName=IP:127.0.0.1', '-keyout', key, '-out', cert], { stdio: 'ignore' })
  const pub = new X509Certificate(readFileSync(cert)).publicKey.export({ type: 'spki', format: 'der' })
  return { cert, key, spki: createHash('sha256').update(pub).digest('base64') }
}
async function waitForHealth(child, http) {
  for (let i = 0; i < 80; i++) {
    assert.equal(child.exitCode, null, 'ar-studio exited before readiness')
    const response = await http.get('/api/health', { timeout: 750 }).catch(() => null)
    if (response?.ok() && (await response.json()).ok) return
    await pause(100)
  }
  throw new Error('ar-studio health check timed out')
}

// There is no static pilot export in the bundle. The unit oracle and browser
// checks use the very same gateway and scanner that ship with the application.
export async function withPilot(check, { readonly = false } = {}) {
  const original = realpathSync(process.env.AR_STUDIO_PILOT_RUNS || join(homedir(), 'worktrees/ar-phase-b-pilot/runs'))
  const scratch = realpathSync(tmpdir())
  assert(scratch !== original && !scratch.startsWith(original + '/'), 'Use a temporary directory outside the pilot')
  const before = treeHash(original)
  const root = mkdtempSync(join(scratch, 'studio-test-'))
  const bin = join(root, 'ar-studio')
  const db = join(root, 'state', 'studio.sqlite')
  const runs = join(root, 'runs')
  let child, http
  try {
    cpSync(original, runs, { recursive: true, errorOnExist: true, force: false })
    assert.equal(treeHash(runs), before, 'Scratch runs must be byte-identical')
    const localGo = join(homedir(), '.local/go/bin/go')
    const go = existsSync(localGo) ? localGo : 'go'
    execFileSync(go, ['build', '-o', bin, './cmd/ar-studio'], { cwd: repo, stdio: 'inherit' })
    const accounts = {}
    for (const role of ['owner', 'advisor']) {
      const login = role === 'owner' ? 'owner' : `test-${role}`
      const password = randomBytes(32).toString('base64url')
      execFileSync(bin, ['user', 'add', '--db', db, '--login', login, '--role', role, '--password-stdin'], { input: password })
      accounts[role] = { login, password }
    }
    const { cert, key, spki } = certificate(root)
    const address = `127.0.0.1:${await freePort()}`
    const url = `https://${address}`
    // No clearance policy or executable configured: no actual computation can
    // start. The writable copy still exercises hint appends and child intake.
    child = spawn(bin, ['serve', '--addr', address, '--db', db, '--runs-dir', runs, '--runner', readonly ? 'readonly' : 'local',
      '--ar-bin', '', '--tls-cert', cert, '--tls-key', key], { stdio: ['ignore', 'ignore', 'inherit'] })
    http = await request.newContext({ baseURL: url, ignoreHTTPSErrors: true })
    await waitForHealth(child, http)
    return await check({ url, runs, accounts, http, spki })
  } finally {
    if (child && child.exitCode === null && child.signalCode === null) {
      const closed = once(child, 'exit')
      child.kill('SIGTERM')
      await closed
    }
    await http?.dispose()
    rmSync(root, { recursive: true, force: true })
    assert.equal(treeHash(original), before, 'Real pilot bytes changed')
  }
}
