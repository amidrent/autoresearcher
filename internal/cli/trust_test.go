package cli

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/base64"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/tracks"
)

func trustArgs(dir, templates string) []string {
	return []string{"trust-init", "--dir", dir, "--templates-dir", templates,
		"--hc-space-bin", "/bin/false", "--hc-bin", "/bin/false", "--bwrap-bin", "/bin/false"}
}

func runTrust(t *testing.T, want int, args ...string) string {
	t.Helper()
	var out bytes.Buffer
	if got := Run(t.Context(), args, &out, &out); got != want {
		t.Fatalf("trust-init exit %d, want %d: %s", got, want, out.String())
	}
	return out.String()
}

func trustMode(t *testing.T, name string, want os.FileMode) {
	t.Helper()
	st, err := os.Lstat(name)
	if err != nil || st.Mode() != want {
		t.Fatalf("%s: expected mode %v, stat %v (%v)", name, want, st, err)
	}
}

func trustRead(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func checkTrust(t *testing.T, dir, output string) map[string]string {
	t.Helper()
	for _, rel := range []string{".", "keys", "runners"} {
		trustMode(t, filepath.Join(dir, rel), os.ModeDir|0700)
	}
	path := filepath.Join(dir, "clearance-policy.json")
	trustMode(t, path, 0600)
	p, err := novelty.LoadPolicy(path)
	if err != nil {
		t.Fatal(err)
	}
	if p.SchemaVersion != 2 || !p.RequireAlphaXiv || !p.RequireCrossref || !p.RequireSemanticScholar ||
		!p.RequireOpenAlexKey || !p.AllowPrivate || !slices.Equal(p.AllowedRedTeamFamilies, []string{"google", "openai"}) {
		t.Fatal("not the production policy")
	}
	for model, family := range map[string]string{"gemini-4-neon": "google", "gpt-6.3-astra": "openai",
		"gpt-6.3-astra-persistent": "openai", "claude-opus-5-5-high": "anthropic"} {
		if p.ModelToFamily(model) != family {
			t.Fatalf("missing %s binding", model)
		}
	}
	keys := map[string]string{}
	files, err := os.ReadDir(filepath.Join(dir, "keys"))
	if err != nil || len(files) != 5 {
		t.Fatal("expected exactly five signing keys")
	}
	for name, pub := range map[string][]byte{"owner": p.OwnerPub, "sweep": p.SweepPub,
		"redteam-google": p.RedTeamPubs["google"], "redteam-openai": p.RedTeamPubs["openai"],
		"redteam-anthropic": p.RedTeamPubs["anthropic"]} {
		file := filepath.Join(dir, "keys", name+".ed25519")
		trustMode(t, file, 0600)
		keys[name] = strings.TrimSpace(trustRead(t, file))
		key, err := base64.StdEncoding.Strict().DecodeString(keys[name])
		if err != nil || len(key) != ed25519.PrivateKeySize || !bytes.Equal(ed25519.NewKeyFromSeed(key[:32]), key) ||
			!bytes.Equal(key[32:], pub) || strings.Contains(output+trustRead(t, path), keys[name]) {
			t.Fatalf("bad or disclosed %s key", name)
		}
	}
	return keys
}

func TestTrustInitPolicyPreservationAndRotation(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "new", "trust")
	templates := filepath.Join(t.TempDir(), "templates")
	args := trustArgs(dir, templates)
	keys := checkTrust(t, dir, runTrust(t, 0, args...))
	pi := filepath.Join(templates, "pi-neon-ro.md")
	trustMode(t, pi, 0600)
	text := trustRead(t, pi)
	if !strings.Contains(text, "command: /usr/local/bin/pi --provider google-ai-ultra --model gemini-4-neon --thinking high --tools read,grep,find,ls") ||
		strings.Contains(text, "bash") || strings.Contains(text, "write") || strings.Contains(text, "edit") {
		t.Fatal("unsafe or missing pi-neon-ro template")
	}
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	copyPath := filepath.Join(dir, "runners", "ar-redteam-runner.py")
	trustMode(t, copyPath, 0600)
	if trustRead(t, copyPath) != trustRead(t, filepath.Join(repo, "scripts/ar-redteam-runner.py")) {
		t.Fatal("runner snapshot differs from installation source")
	}
	for family, template := range map[string]string{"google": "pi-neon-ro", "openai": "codex-astra-ro", "anthropic": "devin-opus-ro"} {
		path := filepath.Join(dir, "runners", "redteam-"+family)
		trustMode(t, path, 0700)
		shim := trustRead(t, path)
		if !strings.HasPrefix(shim, "#!/bin/sh\nexec python3 -I -B '"+copyPath+"' ") ||
			!strings.Contains(shim, template) || strings.Contains(shim, repo+"/scripts/") {
			t.Fatalf("unisolated %s route", family)
		}
	}
	if err := os.Remove(pi); err != nil {
		t.Fatal(err)
	}
	preserved := checkTrust(t, dir, runTrust(t, 0, args...))
	trustMode(t, pi, 0600)
	for role, key := range keys {
		if key != preserved[role] {
			t.Fatal("reinstall unexpectedly rotated", role)
		}
	}
	if err := os.Remove(filepath.Join(dir, "keys", "owner.ed25519")); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
	if strings.TrimSpace(trustRead(t, filepath.Join(dir, "keys", "sweep.ed25519"))) != keys["sweep"] {
		t.Fatal("partial install changed remaining keys")
	}
	rotated := checkTrust(t, dir, runTrust(t, 0, append(args, "--force")...))
	for role, key := range keys {
		if key == rotated[role] {
			t.Fatal("--force did not rotate", role)
		}
	}
}

func TestTrustInitRejectsLocalSymlinkAndUnsafeMaterial(t *testing.T) {
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	templates := filepath.Join(t.TempDir(), "templates")
	link := filepath.Join(t.TempDir(), "link")
	if err := os.Symlink(repo, link); err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"", ".", repo, filepath.Join(repo, "new-trust"), link, filepath.Join(link, "new-trust")} {
		runTrust(t, 2, trustArgs(path, templates)...)
	}
	dir := t.TempDir()
	if err := os.Chmod(dir, 0700); err != nil {
		t.Fatal(err)
	}
	args := trustArgs(dir, templates)
	runTrust(t, 2, append(args, "--hc-bin", "hc")...)
	if err := os.Symlink(t.TempDir(), filepath.Join(dir, "keys")); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, append(args, "--force")...)
	dir = filepath.Join(t.TempDir(), "trust")
	args = trustArgs(dir, templates)
	runTrust(t, 0, args...)
	owner := filepath.Join(dir, "keys", "owner.ed25519")
	if err := os.Chmod(owner, 0644); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
	if err := os.Chmod(owner, 0600); err != nil {
		t.Fatal(err)
	}
	sweep := trustRead(t, filepath.Join(dir, "keys", "sweep.ed25519"))
	if err := os.WriteFile(owner, []byte(sweep), 0600); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
	if err := os.Remove(filepath.Join(dir, "clearance-policy.json")); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
}

func TestTrustInitDirectoryBoundaries(t *testing.T) {
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	parent := t.TempDir()
	link := filepath.Join(parent, "alias")
	if err := os.Symlink(repo, link); err != nil {
		t.Fatal(err)
	}
	dir, templates := filepath.Join(parent, "trust"), t.TempDir()
	for _, mode := range []os.FileMode{0755, 0777} {
		unsafe := t.TempDir()
		if err := os.Chmod(unsafe, mode); err != nil {
			t.Fatal(err)
		}
		runTrust(t, 2, trustArgs(unsafe, templates)...)
	}
	if err := os.Chmod(templates, 0777); err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{templates, repo, filepath.Join(repo, "templates"), link, filepath.Join(link, "templates")} {
		runTrust(t, 2, trustArgs(dir, path)...)
	}
	if err := os.Chmod(templates, 0775); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 0, trustArgs(dir, templates)...)
	// A relative symlink to another directory inside the root must also fail.
	if err := os.Rename(filepath.Join(dir, "runners"), filepath.Join(dir, "real")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("real", filepath.Join(dir, "runners")); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, trustArgs(dir, templates)...)
}

func TestTrustInitRejectsAliasedPrivateFiles(t *testing.T) {
	for _, tc := range []struct{ path, damage string }{
		{"keys/owner.ed25519", "hardlink"}, {"clearance-policy.json", "hardlink"},
		{"clearance-policy.json", "mode"}, {"clearance-policy.json", "symlink"},
	} {
		t.Run(tc.path+"/"+tc.damage, func(t *testing.T) {
			dir := filepath.Join(t.TempDir(), "trust")
			args := trustArgs(dir, filepath.Join(t.TempDir(), "templates"))
			runTrust(t, 0, args...)
			path := filepath.Join(dir, tc.path)
			var err error
			switch tc.damage {
			case "hardlink":
				err = os.Link(path, path+".alias")
			case "mode":
				err = os.Chmod(path, 0644)
			case "symlink":
				if err = os.Rename(path, path+".real"); err == nil {
					err = os.Symlink(filepath.Base(path)+".real", path)
				}
			}
			if err != nil {
				t.Fatal(err)
			}
			runTrust(t, 2, args...)
		})
	}
}

func TestReadRunnerRejectsUnsafeSource(t *testing.T) {
	repo := t.TempDir()
	if err := os.Mkdir(filepath.Join(repo, "scripts"), 0700); err != nil {
		t.Fatal(err)
	}
	name := filepath.Join(repo, "scripts", runnerFile)
	if err := os.Symlink("/bin/true", name); err != nil {
		t.Fatal(err)
	}
	if _, err := readRunner(repo, runnerFile); err == nil {
		t.Fatal("accepted symlinked script")
	}
	if err := os.Remove(name); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(name, make([]byte, (1<<20)+1), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := readRunner(repo, runnerFile); err == nil {
		t.Fatal("accepted oversized script")
	}
}

func fixtureRunner(t *testing.T, home string) string {
	t.Helper()
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	// Use a disposable checkout and a synthetic passwd home. The integration
	// test must neither mutate the checkout nor consult the owner's OAuth file.
	data := fmt.Sprintf("import pwd, types\npwd.getpwuid = lambda uid: types.SimpleNamespace(pw_dir=%q)\n", home)
	data += trustRead(t, filepath.Join(repo, "scripts", runnerFile))
	fixture := t.TempDir()
	inputs := map[string]string{"scripts/" + runnerFile: data, "research/v6/do_not_duplicate_2026_12.json": "{}"}
	for _, name := range []string{pcRunnerFile, proofRunnerFile, lspRunnerFile} {
		inputs["scripts/"+name] = trustRead(t, filepath.Join(repo, "scripts", name))
	}
	for rel, content := range inputs {
		path := filepath.Join(fixture, rel)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(fixture)
	return filepath.Join(fixture, "scripts", runnerFile)
}

func TestTrustInitRunnerWithScrubbedEnvironment(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	source := fixtureRunner(t, home)
	dir := filepath.Join(home, "owner's trust $HOME")
	bin := filepath.Join(home, "mock core")
	const core = `#!/usr/bin/python3 -B
import json, os, pathlib, re, sys
nonce = pathlib.Path(os.environ['HOME']) / 'nonce'
cmd = sys.argv[1]
if cmd == 'keep':
    print('{"keep":false}')
elif cmd == 'wait':
    print('{"ended":true,"status":"idle","reason":"status"}')
elif cmd == 'send':
    nonce.write_text(re.search(r'nonce=([a-f0-9]{32})', sys.argv[-1]).group(1))
    print('{"started":true,"wait":{"ended":true,"status":"done","reason":"status"}}')
elif cmd == 'read':
    payload = '{"verdict":"INCONCLUSIVE","summary":"checked","killed_by_urls":[]}'
    print(json.dumps(dict(complete=True, text=f'BEGIN-{nonce.read_text()}\n{payload}\nEND-{nonce.read_text()}')))
elif cmd not in ('Autoresearcher', 'kill', 'rm'):
    sys.exit(1)
`
	if err := os.WriteFile(bin, []byte(core), 0700); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 0, "trust-init", "--dir", dir, "--hc-space-bin", bin, "--hc-bin", bin, "--bwrap-bin", "/bin/false")
	trustMode(t, filepath.Join(home, ".config/herdr-core/templates/pi-neon-ro.md"), 0600)
	runners := filepath.Join(dir, "runners")
	// Neither a changed/missing source nor a sibling stdlib shadow may affect
	// the installed shim. Run it under the real Go transport environment.
	for _, file := range []string{source, filepath.Join(runners, "json.py")} {
		if err := os.WriteFile(file, []byte("raise SystemExit(99)\n"), 0600); err != nil {
			t.Fatal(err)
		}
	}
	runInstalledShim(t, runners)
	if err := os.Remove(source); err != nil {
		t.Fatal(err)
	}
	runInstalledShim(t, runners)
}

func TestPCInstallUpgradeAndSignatureInterop(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	fixtureRunner(t, home)
	dir, bin := filepath.Join(home, "external trust"), filepath.Join(home, "fake core")
	const core = `#!/usr/bin/python3 -B
import json, os, pathlib, re, sys
home = pathlib.Path(os.environ['HOME'])
cmd = sys.argv[1]
if cmd == 'keep':
    print('{"keep":false}')
elif cmd == 'wait':
    print('{"ended":true,"status":"idle","reason":"status"}')
elif cmd == 'send':
    (home/'nonce').write_text(re.search(r'nonce=([a-f0-9]{32})',sys.argv[-1]).group(1))
    (home/'role').write_text('router' if sys.argv[-1].startswith('Select a proof format') else 'editor')
    print('{"started":true,"wait":{"ended":true,"status":"done","reason":"status"}}')
elif cmd == 'read':
    nonce = (home/'nonce').read_text()
    if (home/'role').read_text() == 'editor':
        audit = dict(schema_version='ar.editor_audit.v1', page_visual_checks=[], findings=[], prior_finding_resolutions=[], verdict='APPROVE', downgrade_to='')
    else:
        audit = dict(mode='full_proof',proof_allocation=dict(main_text=['Solution.main'],appendix=[],blueprint=[]))
    payload = json.dumps(dict(report='A short proof of α < β.\n',structured=audit))
    print(json.dumps(dict(complete=True, text=f'BEGIN-{nonce}\n{payload}\nEND-{nonce}')))
elif cmd not in ('Autoresearcher','kill','rm'):
    sys.exit(1)
`
	if err := os.WriteFile(bin, []byte(core), 0700); err != nil {
		t.Fatal(err)
	}
	args := []string{"trust-init", "--dir", dir, "--hc-space-bin", bin, "--hc-bin", bin, "--bwrap-bin", "/bin/false"}
	keys := checkTrust(t, dir, runTrust(t, 0, args...))
	runners := filepath.Join(dir, "runners")
	policy := filepath.Join(dir, policyFile)
	p, err := novelty.LoadPolicy(policy)
	if err != nil {
		t.Fatal(err)
	}
	before := map[string]os.FileInfo{}
	for name, key := range keys {
		file := filepath.Join(dir, "keys", name+".ed25519")
		if trustRead(t, file) != key+"\n" {
			t.Fatal("noncanonical key")
		}
		before[file], err = os.Lstat(file)
		if err != nil {
			t.Fatal(err)
		}
	}
	before[policy], err = os.Lstat(policy)
	if err != nil {
		t.Fatal(err)
	}
	for pass := range 2 {
		if pass == 1 {
			preserved := checkTrust(t, dir, runTrust(t, 0, args...))
			for name, key := range keys {
				if preserved[name] != key {
					t.Fatal("key rotated", name)
				}
			}
			for path, st := range before {
				now, err := os.Lstat(path)
				if err != nil || !os.SameFile(st, now) {
					t.Fatal("replaced trust material", path)
				}
			}
		}
		installed := filepath.Join(runners, pcRunnerFile)
		trustMode(t, installed, 0600)
		if trustRead(t, installed) != trustRead(t, filepath.Join("scripts", pcRunnerFile)) {
			t.Fatal("PC snapshot mismatch")
		}
		for _, route := range reviewRoutes {
			for _, role := range []string{"router", "formalist", "a_star", "editor", "drafter"} {
				file := filepath.Join(runners, "pc-"+role+"-"+route.family)
				trustMode(t, file, 0700)
				shim := trustRead(t, file)
				if !strings.Contains(shim, "'--role' '"+role+"'") || !strings.Contains(shim, installed) || strings.Contains(shim, "--template") {
					t.Fatal("unsafe PC shim", role)
				}
				if pass == 0 {
					if err := os.Remove(file); err != nil {
						t.Fatal(err)
					}
				}
			}
		}
		if pass == 0 {
			if err := os.Remove(installed); err != nil {
				t.Fatal(err)
			}
		}
	}
	verifyInstalledPC(t, runners, p)
}

func verifyInstalledPC(t *testing.T, runners string, p novelty.Policy) {
	hash := func(s string) string { return fmt.Sprintf("%x", sha256.Sum256([]byte(s))) }
	run := func(role string, bindings any, files map[string][]byte, env any) (string, string) {
		t.Helper()
		input, err := novelty.Canonical(map[string]any{"bindings": bindings, "task": "Review the mathematical evidence.", "evidence": files})
		if err != nil {
			t.Fatal(err)
		}
		out, err := novelty.RunCommand(t.Context(), runners, filepath.Join(runners, "pc-"+role+"-google"), nil, input, nil)
		if err != nil {
			t.Fatal("installed PC shim", role, err)
		}
		var result struct {
			Envelope   any    `json:"envelope"`
			Report     string `json:"report"`
			Structured string `json:"structured"`
		}
		result.Envelope = env
		if err := novelty.Decode(out, &result); err != nil {
			t.Fatal(err)
		}
		return result.Report, result.Structured
	}
	files := map[string][]byte{"06_paper/proof_profile.json": []byte("{}")}
	var router paper.ModeDecisionEnvelope
	report, structured := run("router", map[string]string{"venue_profile": "formal-math", "proof_profile_sha256": hash("{}")}, files, &router)
	if router.Decision.Rationale != report || !novelty.VerifyV3(p, novelty.V3ModeDecision, router.Decision, router.Signature) || paper.ValidateModeDecision(router.Decision) != nil {
		t.Fatal("invalid router signature")
	}
	raw, err := novelty.Canonical(router.Decision)
	if err != nil || string(raw) != structured {
		t.Fatal("wrong router payload")
	}
	for _, path := range []string{"01_intake/Challenge.lean", "01_intake/source_extracts.md", "07_referee/DEFENSE_RU.md", "06_paper/explorer/draft.html", "06_paper/paper.tex", "06_paper/paper.pdf", "06_paper/references.bib", "06_paper/mode_decision.json", "06_paper/claim_map.json", "06_paper/table_metrics.json", "06_paper/bib_verification.json", "06_paper/contour0_receipt.json"} {
		files[path] = []byte("{}")
	}
	files["05_verify/audit-receipt.json"] = []byte(`{"solution_files":[]}`)
	files["06_paper/build_meta.json"] = []byte(`{"figure_inputs":[]}`)
	files["06_paper/pdf_visual_lint.json"] = []byte(`{"pages":[]}`)
	h := hash("{}")
	bindings := paper.ReviewBindingsV2{RunID: "test", Round: 1, VenueProfile: "formal-math", ChallengeSHA256: h, PaperTeXSHA256: h, ReferencesBibSHA256: h, PaperPDFSHA256: h, ClaimMapSHA256: h, TableMetricsSHA256: h, DefenseRUSHA256: h, SourceExtractsSHA256: h, ProofProfileSHA256: h, ModeDecisionSHA256: h, BibVerificationSHA256: h, ExplorerDraftSHA256: h, Contour0ReceiptSHA256: h, AuditReceiptSHA256: hash(string(files["05_verify/audit-receipt.json"])), BuildMetaSHA256: hash(string(files["06_paper/build_meta.json"])), PDFVisualLintSHA256: hash(string(files["06_paper/pdf_visual_lint.json"]))}
	var review paper.PCReviewEnvelope
	report, structured = run("editor", bindings, files, &review)
	if review.Bindings != bindings || review.ReportSHA256 != hash(report) || review.StructuredOutputSHA256 != hash(structured) || !novelty.VerifyV3(p, novelty.V3PCReview, review, review.Signature) {
		t.Fatal("policy did not authenticate installed PC shim")
	}
	files["04_proof/citations_trace.json"] = []byte(`{"entries":[]}`)
	bindings.CitationsTraceSHA256 = hash(string(files["04_proof/citations_trace.json"]))
	review = paper.PCReviewEnvelope{}
	run("editor", bindings, files, &review)
	if review.Bindings != bindings || !novelty.VerifyV3(p, novelty.V3PCReview, review, review.Signature) {
		t.Fatal("PC runner did not sign the proof citation binding")
	}
	for _, field := range []*string{&review.ReportSHA256, &review.StructuredOutputSHA256, &review.Bindings.CitationsTraceSHA256} {
		saved := *field
		*field = hash("changed")
		if novelty.VerifyV3(p, novelty.V3PCReview, review, review.Signature) {
			t.Fatal("unsigned digest")
		}
		*field = saved
	}
}

func TestTrustProofInstallAndOfflineIndex(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	fixtureRunner(t, home)
	trust := filepath.Join(home, "trust")
	args := trustArgs(trust, filepath.Join(home, "templates"))
	keys := checkTrust(t, trust, runTrust(t, 0, args...))
	if _, err := os.Stat(filepath.Join(trust, "mathlib-index")); !os.IsNotExist(err) {
		t.Fatal("index created without pinned Mathlib")
	}
	lean := filepath.Join(home, "verification/lean")
	elan := filepath.Join(home, ".elan")
	t.Setenv("ELAN_HOME", elan)
	rev := strings.Repeat("a", 40)
	for path, body := range map[string]string{
		filepath.Join(lean, "lake-manifest.json"):                                    `{"packages":[{"name":"mathlib","rev":"` + rev + `"}]}`,
		filepath.Join(lean, "lean-toolchain"):                                        "test/lean:v1\n",
		filepath.Join(elan, "toolchains/test--lean---v1/src/lean/Init/Prelude.lean"): "def identity (n : Nat) : Nat := n\n",
		filepath.Join(lean, ".lake/packages/mathlib/.git/HEAD"):                      rev + "\n",
		filepath.Join(lean, ".lake/packages/mathlib/Mathlib/Example.lean"):           "def sample (xs : List Nat) : Nat := 0\n",
	} {
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	args = append(args, "--lean-root", lean)
	owner := filepath.Join(trust, "keys", "owner.ed25519")
	if err := os.Rename(owner, owner+".missing"); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
	if _, err := os.Lstat(filepath.Join(trust, "mathlib-index")); !os.IsNotExist(err) {
		t.Fatal("indexed Mathlib before rejecting incomplete trust material")
	}
	if err := os.Rename(owner+".missing", owner); err != nil {
		t.Fatal(err)
	}
	preserved := checkTrust(t, trust, runTrust(t, 0, args...))
	for name, key := range keys {
		if preserved[name] != key {
			t.Fatal("rotated", name)
		}
	}
	hits, err := proof.LoogleLocal(t.Context(), trust, lean, "List Nat → Nat", 10)
	if err != nil || len(hits) == 0 {
		t.Fatal("offline index unusable", err)
	}
	for _, name := range []string{proofRunnerFile, lspRunnerFile} {
		path := filepath.Join(trust, "runners", name)
		trustMode(t, path, 0600)
		if trustRead(t, path) != trustRead(t, filepath.Join("scripts", name)) {
			t.Fatal("wrong runner snapshot", name)
		}
	}
	shims, err := filepath.Glob(filepath.Join(trust, "runners", "proof-*"))
	if err != nil || len(shims) != 8 {
		t.Fatal("wrong proof runner inventory", err)
	}
	for _, family := range []string{"google", "openai"} {
		for _, role := range []string{"strategist", "formalizer", "simplify-finder", "simplify-editor"} {
			name := filepath.Join(trust, "runners", "proof-"+role+"-"+family)
			trustMode(t, name, 0700)
			body := trustRead(t, name)
			if !strings.Contains(body, proofRunnerFile) || !strings.Contains(body, "'--role' '"+role+"'") || !strings.Contains(body, "'--family' '"+family+"'") {
				t.Fatal("wrong proof route", name)
			}
		}
	}
	if err := os.WriteFile(filepath.Join(lean, ".lake/packages/mathlib/.git/HEAD"), []byte(strings.Repeat("e", 40)), 0600); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
}

func TestInstalledSimplifyRunner(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	fixtureRunner(t, home)
	dir, bin := filepath.Join(home, "trust"), filepath.Join(home, "core")
	const core = `#!/usr/bin/python3 -B
import json,os,pathlib,re,socket,sys
home=pathlib.Path(os.environ['HOME'])
cmd=sys.argv[1]
if cmd=='Autoresearcher':
    evidence=pathlib.Path(sys.argv[sys.argv.index('--cwd')+1])
    role=json.loads((evidence/'input.json').read_bytes())['role']
    (home/'role').write_text(role)
    sock=next(a for a in sys.argv if a.endswith('/ar-tools.sock') and a!='/run/ar-tools.sock')
    with socket.socket(socket.AF_UNIX) as client:
        client.connect(sock)
        client.sendall(b'{"tool":"not_allowed","arguments":{}}\n')
        if json.loads(client.recv(4096))['error']!='tool_not_allowed': sys.exit(1)
    if role=='simplify-finder':
        if '--bind-fd' in sys.argv or not (evidence/'Solution/Main.lean').exists(): sys.exit(1)
    else:
        rw=pathlib.Path(next(a for a in sys.argv if a.endswith('/.simplify_work/Solution')))
        if not (evidence/'findings.json').exists(): sys.exit(1)
        (rw/'Main.lean').write_text('theorem x : True := trivial\n')
elif cmd=='keep': print('{"keep":false}')
elif cmd=='wait': print('{"ended":true,"status":"idle","reason":"status"}')
elif cmd=='send':
    (home/'nonce').write_text(re.search(r'nonce=([a-f0-9]{32})',sys.argv[-1]).group(1))
    print('{"started":true,"wait":{"ended":true,"status":"done","reason":"status"}}')
elif cmd=='read':
    nonce=(home/'nonce').read_text()
    data={'findings_applied':['p1']} if (home/'role').read_text()=='simplify-editor' else {'schema_version':'ar.simplify_findings.v1','findings':[]}
    payload=json.dumps(dict(structured_json=data,summary_md='Checked.'))
    print(json.dumps(dict(complete=True,text=f'BEGIN-{nonce}\n{payload}\nEND-{nonce}')))
elif cmd not in ('kill','rm'): sys.exit(1)
`
	mustOK := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	mustOK(os.WriteFile(bin, []byte(core), 0700))
	runTrust(t, 0, "trust-init", "--dir", dir, "--hc-space-bin", bin, "--hc-bin", bin, "--bwrap-bin", "/bin/false")
	budget, err := proof.NewBudgetAtDir(t.TempDir())
	mustOK(err)
	defer budget.Close()
	opts := proof.SimplifyOptions{RunDir: t.TempDir(), TrustDir: dir}
	work := filepath.Join(opts.RunDir, "04_proof/.simplify_work")
	mustOK(os.MkdirAll(work, 0700))
	run := installedSimplifyRunner(opts, budget)
	turn := proof.SimplifyTurn{ControllerTabID: "simplify-finder-fixture", RunID: "proof-test", Role: "simplify-finder", Family: "google", Pass: 1, TargetDecl: "x", EvidenceFiles: map[string][]byte{"Challenge.lean": []byte("def x : Prop := True\n"), "Solution/Main.lean": []byte("theorem x : True := by trivial\n")}}
	data, err := run(t.Context(), turn)
	mustOK(err)
	mustOK(proof.Decode(data, &proof.SimplifyFindings{}))
	turn.Role, turn.Family, turn.ControllerTabID = "simplify-editor", "openai", "simplify-editor-fixture"
	turn.RWDir = filepath.Join(work, "pass1/Solution")
	mustOK(os.MkdirAll(turn.RWDir, 0700))
	file := filepath.Join(turn.RWDir, "Main.lean")
	mustOK(os.WriteFile(file, turn.EvidenceFiles["Solution/Main.lean"], 0600))
	delete(turn.EvidenceFiles, "Solution/Main.lean")
	turn.Solution, err = proof.PinDir(turn.RWDir)
	mustOK(err)
	defer turn.Solution.Close()
	data, err = run(t.Context(), turn)
	mustOK(err)
	mustOK(turn.Solution.Verify())
	if string(data) != `{"findings_applied":["p1"]}` || trustRead(t, file) != "theorem x : True := trivial\n" {
		t.Fatal("editor response or pinned tree not harvested")
	}
}

func runInstalledShim(t *testing.T, runners string) {
	t.Helper()
	input := []byte(`{"public_search_terms":["selection"],"evidence":[]}`)
	out, err := novelty.RunCommand(t.Context(), runners, filepath.Join(runners, "redteam-google"), nil, input, nil)
	var result struct {
		Model   string   `json:"served_model"`
		Verdict string   `json:"verdict"`
		Summary string   `json:"summary"`
		URLs    []string `json:"killed_by_urls"`
	}
	if err != nil || novelty.Decode(out, &result) != nil || result.Model != "gemini-4-neon" || result.Verdict != "INCONCLUSIVE" {
		t.Fatalf("shim failed under novelty.RunCommand: %v", err)
	}
}
