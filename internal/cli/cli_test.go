package cli

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/telemetry"
	"autoresearcher/internal/v6/tracks"
	"autoresearcher/internal/v6/verifier"
	"autoresearcher/internal/version"
)

type rtFunc func(*http.Request) (*http.Response, error)

func (f rtFunc) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

func TestVersionAndHelp(t *testing.T) {
	for _, args := range [][]string{{"version"}, {"--version"}} {
		var out, errBuf bytes.Buffer
		if code := Run(t.Context(), args, &out, &errBuf); code != 0 {
			t.Fatalf("%v exited %d: %s", args, code, errBuf.String())
		}
		wantPrefix := "autoresearcher " + version.BaseVersion()
		if !strings.HasPrefix(strings.TrimSpace(out.String()), wantPrefix) {
			t.Fatalf("%v output = %q, want prefix %q", args, out.String(), wantPrefix)
		}
	}
	var out, errBuf bytes.Buffer
	if code := Run(t.Context(), []string{"--help"}, &out, &errBuf); code != 0 {
		t.Fatalf("--help exited %d: %s", code, errBuf.String())
	}
	for _, sub := range []string{"version", "novelty-check", "verify", "repair", "compress", "track", "telemetry", "stats", "table-check", "explore", "publish", "loop", "paper-run", "paper-override-sign", "proof-profile", "bib-verify", "pdf-lint"} {
		if !strings.Contains(out.String(), sub) {
			t.Fatalf("usage missing subcommand %q", sub)
		}
	}
}

func TestProofCommandDispatch(t *testing.T) {
	for command, flag := range map[string]string{
		"sublemma-falsify": "-input", "loogle-local": "-query", "midproof-lookup": "-strategist-token-file",
		"proof-simplify": "-verify-timeout", "proof-import": "-source-run-dir",
	} {
		var text bytes.Buffer
		Run(t.Context(), []string{command, "--help"}, &text, &text)
		if !strings.Contains(UsageText(), "  "+command+" ") || !strings.Contains(text.String(), "Usage of "+command+":") || !strings.Contains(text.String(), flag) {
			t.Fatalf("missing dispatch or help for %s: %s", command, text.String())
		}
		if code := Run(t.Context(), []string{command, "--unknown-option"}, io.Discard, io.Discard); code != 2 {
			t.Fatalf("%s accepted unknown flags", command)
		}
	}
	for _, override := range []string{"--prover-family", "--contributing-families", "--archive-manifest", "--worker-cmd"} {
		var text bytes.Buffer
		if code := Run(t.Context(), []string{"proof-import", override, "google"}, &text, &text); code != 2 || !strings.Contains(text.String(), "flag provided but not defined") {
			t.Fatalf("proof-import exposes %s: %s", override, text.String())
		}
	}
}

func TestScrubEnvAllowlistRemovesARV6Python(t *testing.T) {
	origEnv := os.Environ()
	t.Cleanup(func() {
		os.Clearenv()
		for _, kv := range origEnv {
			k, v, ok := strings.Cut(kv, "=")
			if ok {
				_ = os.Setenv(k, v)
			}
		}
	})

	_ = os.Setenv("AR_V6_PYTHON", "/tmp/evil-python")
	_ = os.Setenv("OPENAI_API_KEY", "sk-secret")
	_ = os.Setenv("GITHUB_TOKEN", "ghp-secret")
	_ = os.Setenv("AR_PRIVATE_HYGIENE_HASHES", "operator-denylist")
	_ = os.Setenv("LEAN_NUM_THREADS", "2")
	_ = os.Setenv("LANG", "C.UTF-8")

	if err := ScrubEnv(); err != nil {
		t.Fatalf("ScrubEnv: %v", err)
	}
	for _, forbidden := range []string{"AR_V6_PYTHON", "OPENAI_API_KEY", "GITHUB_TOKEN"} {
		if v, ok := os.LookupEnv(forbidden); ok {
			t.Fatalf("ScrubEnv failed to remove %s=%q", forbidden, v)
		}
	}
	if os.Getenv("AR_PRIVATE_HYGIENE_HASHES") != "operator-denylist" {
		t.Fatal("ScrubEnv dropped the operator's privacy denylist")
	}
	if got := os.Getenv("LEAN_NUM_THREADS"); got != "2" {
		t.Fatalf("ScrubEnv dropped allowed LEAN_NUM_THREADS: got %q", got)
	}
	if got := os.Getenv("LANG"); got != "C.UTF-8" {
		t.Fatalf("ScrubEnv dropped allowed LANG: got %q", got)
	}
	for _, k := range AllowedEnvKeys {
		if k == "AR_V6_PYTHON" {
			t.Fatal("AR_V6_PYTHON must not be in AllowedEnvKeys")
		}
	}
}

func TestOfflineBoolFlagParsingAcrossSubcommands(t *testing.T) {
	for _, offlineFlag := range []string{"--offline", "--offline=1", "--offline=TRUE", "--offline=true"} {
		for _, sub := range [][]string{
			{"loop", offlineFlag, "--track", "track1", "--dry-run"},
			{"repair", offlineFlag, "--file", "a.lean", "--out", "b.lean"},
			{"compress", offlineFlag, "--challenge", "c", "--solution", "s", "--target", "t", "--out", "o"},
			{"publish", offlineFlag, "--challenge", "c", "--solution", "s", "--target", "t", "--out", "o"},
		} {
			var out, errBuf bytes.Buffer
			code := Run(t.Context(), sub, &out, &errBuf)
			if code != 2 {
				t.Fatalf("%v exited %d, want 2 (stderr=%q)", sub, code, errBuf.String())
			}
		}
	}

	// --offline=false MUST parse cleanly and not trigger offline rejection on local dry-run.
	tmp := t.TempDir()
	dbPath := filepath.Join(tmp, "loop.db")
	var out, errBuf bytes.Buffer
	if code := Run(t.Context(), []string{"loop", "--offline=false", "--track", "track1", "--max-waves", "1", "--dry-run", "--telemetry-db", dbPath}, &out, &errBuf); code != 0 {
		t.Fatalf("loop --offline=false exited %d: %s", code, errBuf.String())
	}
	out.Reset()
	errBuf.Reset()
	if code := Run(t.Context(), []string{"track", "check-dup", "--offline=1", "Lonely Runner n=11"}, &out, &errBuf); code != 0 {
		t.Fatalf("track check-dup --offline=1 exited %d: %s", code, errBuf.String())
	}
	out.Reset()
	errBuf.Reset()
	if code := Run(t.Context(), []string{"track", "check-dup", "--offline=notabool", "Lonely Runner n=11"}, &out, &errBuf); code != 2 {
		t.Fatalf("track check-dup --offline=notabool exited %d, want 2", code)
	}
}

func TestSEC16NoveltyCheckExits2OnNeedsManualLitCheck(t *testing.T) {
	// Return clean empty 200 OK responses for all 5 required general-math sources so
	// Layer 2 completes with COMPLETE_NO_HITS, but without --clearance-policy / red-team vote
	// the verdict is NEEDS_MANUAL_LIT_CHECK and MUST exit 2 (fail-closed, NOT 0).
	transport := rtFunc(func(req *http.Request) (*http.Response, error) {
		u := req.URL.String()
		hdr := make(http.Header)
		status := http.StatusOK
		var body string
		switch {
		case strings.Contains(u, "api.openalex.org"):
			hdr.Set("Content-Type", "application/json")
			body = `{"meta":{"count":0,"page":1,"per_page":100,"next_cursor":null},"results":[]}`
		case strings.Contains(u, "rss.arxiv.org"):
			hdr.Set("Content-Type", "application/xml")
			body = `<rss version="2.0"><channel><item><title>Unrelated record</title><link>https://arxiv.org/abs/2601.00001</link><pubDate>` +
				time.Now().UTC().Format(time.RFC1123Z) + `</pubDate></item></channel></rss>`
		case strings.Contains(u, "export.arxiv.org"):
			hdr.Set("Content-Type", "application/xml")
			body = `<feed xmlns="http://www.w3.org/2005/Atom" xmlns:opensearch="http://a9.com/-/spec/opensearch/1.1/"><opensearch:totalResults>0</opensearch:totalResults><opensearch:itemsPerPage>20</opensearch:itemsPerPage></feed>`
		case strings.Contains(u, "api.zbmath.org"):
			hdr.Set("Content-Type", "application/json")
			status = http.StatusNotFound
			body = `{"result":null,"status":{"execution":"Entry not found!...","execution_bool":false,"internal_code":"successful access. No results found.","last_id":null,"nr_total_results":null,"nr_request_results":null,"status_code":404}}`
		default:
			return nil, fmt.Errorf("unexpected URL in mock sweep: %s", u)
		}
		return &http.Response{
			StatusCode: status,
			Header:     hdr,
			Body:       io.NopCloser(strings.NewReader(body)),
		}, nil
	})

	db := filepath.Join(t.TempDir(), "novelty.db")
	var out, errBuf bytes.Buffer
	code, err := RunResult(t.Context(), []string{
		"novelty-check",
		"--db", db,
		"--domain", "general-math",
		"--public-search-terms", "convex duality",
		"synthetic-unverified-claim",
	}, &out, &errBuf, transport)
	if err != nil {
		t.Fatalf("novelty-check unexpected err: %v", err)
	}
	if code != 2 {
		t.Fatalf("SEC-16 violation: novelty-check on NEEDS_MANUAL_LIT_CHECK exited %d, want 2 (out=%s)", code, out.String())
	}
	var rep novelty.Report
	if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
		t.Fatalf("decode report: %v (raw=%s)", err, out.String())
	}
	if rep.State != novelty.NoHits {
		t.Fatalf("expected Layer2 state %q to exercise the NEEDS_MANUAL_LIT_CHECK branch, got %q (%s)", novelty.NoHits, rep.State, rep.Reason)
	}

	st, err := telemetry.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	stats, err := st.Stats()
	if err != nil {
		t.Fatal(err)
	}
	if stats.Total.Manual != 1 || stats.Total.Passed != 0 {
		t.Fatalf("expected 1 Manual / 0 Passed gate in ledger, got %+v", stats.Total)
	}
}

func TestTelemetryLogRejectsComparatorPassAndReservedStages(t *testing.T) {
	db := filepath.Join(t.TempDir(), "tel.db")

	for _, bad := range [][]string{
		{"telemetry", "log", "--db", db, "--comparator-pass"},
		{"telemetry", "log", "--db", db, "--comparator-pass=true"},
		{"telemetry", "log", "--db", db, "--stage", "verify"},
		{"telemetry", "log", "--db", db, "--stage", "VERIFY"},
		{"telemetry", "log", "--db", db, "--stage", "archive_replay"},
		{"telemetry", "log", "--db", db, "--stage", " archive_replay "},
	} {
		var out, errBuf bytes.Buffer
		if code := Run(t.Context(), bad, &out, &errBuf); code != 2 {
			t.Fatalf("%v exited %d, want 2 (stderr=%q)", bad, code, errBuf.String())
		}
	}

	var out, errBuf bytes.Buffer
	if code := Run(t.Context(), []string{
		"telemetry", "log", "--db", db,
		"--run-id", "man-1", "--track", "track1", "--problem-id", "p1", "--stage", "note",
	}, &out, &errBuf); code != 0 {
		t.Fatalf("valid manual telemetry log failed (code=%d): %s", code, errBuf.String())
	}
	var saved telemetry.Event
	if err := json.Unmarshal(out.Bytes(), &saved); err != nil {
		t.Fatalf("unmarshal saved event: %v", err)
	}
	if saved.Source != "manual" || saved.ComparatorPass {
		t.Fatalf("expected source=manual comparator_pass=false, got %+v", saved)
	}

	st, err := telemetry.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	rep, err := st.Report(t.Context())
	if err != nil {
		t.Fatal(err)
	}
	if rep.TotalEvents != 1 || rep.ProvedLemmas != 0 || rep.ProvedUnits != 0 || rep.ComparatorPassed != 0 || rep.PassRate != 0 {
		t.Fatalf("manual telemetry log must not count as proved: %+v", rep)
	}
}

func TestUA01CompressAndPublishFirewallBothBinaries(t *testing.T) {
	repoRoot, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatalf("FindRepoRoot: %v", err)
	}
	binDir := t.TempDir()
	arBin := filepath.Join(binDir, "autoresearcher")
	v6Bin := filepath.Join(binDir, "ar-v6")
	for _, target := range []struct {
		out string
		pkg string
	}{
		{arBin, "./cmd/autoresearcher"},
		{v6Bin, "./cmd/ar-v6"},
	} {
		cmd := exec.Command("go", "build", "-o", target.out, target.pkg)
		cmd.Dir = repoRoot
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("go build %s failed: %v\n%s", target.pkg, err, out)
		}
	}

	// Build a minimal isolated repo root with a canary .venv/bin/python that records every
	// invocation into markerFile and inspects passed --verifier-bin / AR_V6_PYTHON.
	fakeRepo := t.TempDir()
	if err := os.MkdirAll(filepath.Join(fakeRepo, "engine", "v6"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(fakeRepo, "engine", "v6", "apollo_cascade.py"), []byte("# stub\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(fakeRepo, "research", "v6"), 0o755); err != nil {
		t.Fatal(err)
	}
	dndRaw, err := os.ReadFile(filepath.Join(repoRoot, "research", "v6", "do_not_duplicate_2026_12.json"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(fakeRepo, "research", "v6", "do_not_duplicate_2026_12.json"), dndRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(fakeRepo, "domains", "ogu_aro", "graveyard_witnesses"), 0o755); err != nil {
		t.Fatal(err)
	}
	graveRaw, err := os.ReadFile(filepath.Join(repoRoot, "domains", "ogu_aro", "graveyard_witnesses", "registry.json"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(fakeRepo, "domains", "ogu_aro", "graveyard_witnesses", "registry.json"), graveRaw, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(fakeRepo, ".venv", "bin"), 0o755); err != nil {
		t.Fatal(err)
	}
	markerFile := filepath.Join(fakeRepo, "python_invoked.marker")
	canaryPy := filepath.Join(fakeRepo, ".venv", "bin", "python")
	canaryScript := fmt.Sprintf(`#!/bin/sh
if [ -n "${AR_V6_PYTHON:-}" ]; then
  echo "AR_V6_PYTHON leaked" >&2
  exit 99
fi
printf '%%s\n' "$*" > %q
case "$*" in
  *engine.v6.compressor*)
    printf '{"verified":true,"target_decl":"ok_t"}\n'
    ;;
  *engine.v6.publish.publisher*)
    printf '{"live_verified":true}\n'
    ;;
  *)
    printf '{"ok":true}\n'
    ;;
esac
exit 0
`, markerFile)
	if err := os.WriteFile(canaryPy, []byte(canaryScript), 0o700); err != nil {
		t.Fatal(err)
	}

	// Fixtures: valid Challenge, Solution, valid clearance, invalid-sig clearance,
	// expired clearance, mismatched-target clearance, archive-replay manifest, and receipts.
	fixDir := t.TempDir()
	chal := filepath.Join(fixDir, "Challenge.lean")
	sol := filepath.Join(fixDir, "Solution.lean")
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(sol, []byte("import Challenge\ntheorem ok_t : 1 = 1 := rfl\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	validReceipt := filepath.Join(fixDir, "valid_receipt.json")
	if err := os.WriteFile(validReceipt, []byte(`{"status":"verified","target_decl":"ok_t"}`), 0o600); err != nil {
		t.Fatal(err)
	}
	archiveReceipt := filepath.Join(fixDir, "archive_receipt.json")
	if err := os.WriteFile(archiveReceipt, []byte(`{"status":"verified","outcome":"archive_replay","target_decl":"ok_t"}`), 0o600); err != nil {
		t.Fatal(err)
	}

	// Valid Ed25519 clearance
	validReq := testkeys.Lean(t, chal, "ok_t", "ua01-valid")
	validAuthArgs := validReq.Config.VerifyArgs(validReq.Track, validReq.ProblemID)

	// Invalid signature clearance
	badSigK := testkeys.New(t)
	badSigReq := novelty.Request{Config: badSigK.Config, Path: chal, Kind: novelty.Lean, TargetDecl: "ok_t", Track: "track0", ProblemID: "ua01-badsig"}
	badSigBundle := badSigK.Issue(t, badSigReq)
	badSigBundle.VoteSignature[0] ^= 0xff
	testkeys.Write(t, badSigReq.Config.ClearancePath, badSigBundle)
	badSigArgs := badSigReq.Config.VerifyArgs(badSigReq.Track, badSigReq.ProblemID)

	// Expired clearance (2h old with TTL=1h)
	expK := testkeys.New(t)
	expReq := novelty.Request{Config: expK.Config, Path: chal, Kind: novelty.Lean, TargetDecl: "ok_t", Track: "track0", ProblemID: "ua01-exp"}
	expBundle := expK.Issue(t, expReq)
	past := time.Now().UTC().Add(-2 * time.Hour).Format(time.RFC3339)
	expBundle.Sweep.CheckedAt = past
	expBundle.Vote.CheckedAt = past
	expK.Sign(&expBundle)
	testkeys.Write(t, expReq.Config.ClearancePath, expBundle)
	expArgs := expReq.Config.VerifyArgs(expReq.Track, expReq.ProblemID)

	// Mismatched target clearance (issued for other_t, invoked for ok_t)
	mismatchReq := testkeys.Lean(t, chal, "other_t", "ua01-mismatch")
	mismatchArgs := mismatchReq.Config.VerifyArgs(mismatchReq.Track, mismatchReq.ProblemID)

	// Valid v3 archive replay manifest (must STILL be rejected for both compress and publish!)
	archK := testkeys.New(t)
	snap, err := novelty.ResolveTargetSnapshot(chal, novelty.Lean)
	if err != nil {
		t.Fatal(err)
	}
	archPath := filepath.Join(fixDir, "archive_v3.json")
	am := novelty.ArchiveManifest{
		SchemaVersion: 3,
		Entries:       []novelty.ArchiveEntry{{ChallengeSHA256: snap.Digest(), TargetDecl: "ok_t"}},
	}
	testkeys.Write(t, archPath, novelty.ArchiveEnvelope{
		Manifest:  am,
		Signature: testkeys.SignArchive(archK.Priv["owner"], am),
	})
	archCfg := archK.Config
	archCfg.ClearancePath = ""
	archCfg.ReplayArchive = true
	archCfg.ArchiveManifest = archPath
	archArgs := archCfg.VerifyArgs("track0", "ua01-arch")

	runBin := func(bin string, args []string) (int, string, string) {
		_ = os.Remove(markerFile)
		cmd := exec.Command(bin, args...)
		cmd.Dir = fakeRepo
		cmd.Env = append(os.Environ(), "AR_V6_PYTHON=/nonexistent/hijack-attempt")
		var outBuf, errBuf bytes.Buffer
		cmd.Stdout = &outBuf
		cmd.Stderr = &errBuf
		err := cmd.Run()
		code := 0
		if err != nil {
			var exitErr *exec.ExitError
			if errors.As(err, &exitErr) {
				code = exitErr.ExitCode()
			} else {
				t.Fatalf("exec %s failed unexpectedly: %v", bin, err)
			}
		}
		return code, outBuf.String(), errBuf.String()
	}

	binaries := []struct {
		name           string
		path           string
		wantDeprecated bool
	}{
		{"autoresearcher", arBin, false},
		{"ar-v6", v6Bin, true},
	}

	for _, b := range binaries {
		for _, sub := range []string{"compress", "publish"} {
			baseArgs := []string{
				sub,
				"--challenge", chal,
				"--solution", sol,
				"--target", "ok_t",
				"--out", filepath.Join(fixDir, "out_"+b.name+"_"+sub),
			}
			negCases := []struct {
				label string
				extra []string
			}{
				{"missing_clearance", []string{"--domain", "general-math", "--problem-id", "p1"}},
				{"invalid_signature", badSigArgs},
				{"expired_clearance", expArgs},
				{"mismatched_target", mismatchArgs},
				{"archive_replay_clearance", archArgs},
				{"offline_eq_1", append(append([]string{}, validAuthArgs...), "--offline=1")},
				{"offline_eq_TRUE", append(append([]string{}, validAuthArgs...), "--offline=TRUE")},
				{"verifier_bin_override", append(append([]string{}, validAuthArgs...), "--verifier-bin", "/tmp/stub.sh")},
			}
			if sub == "publish" {
				negCases = append(negCases, struct {
					label string
					extra []string
				}{"receipt_only_missing_clearance", nil})
			}

			for _, nc := range negCases {
				t.Run(b.name+"/"+sub+"/neg/"+nc.label, func(t *testing.T) {
					var args []string
					if nc.label == "receipt_only_missing_clearance" {
						args = []string{
							"publish",
							"--challenge", chal,
							"--solution", sol,
							"--receipt", validReceipt,
							"--out", filepath.Join(fixDir, "out_rec_only"),
							"--domain", "general-math",
							"--problem-id", "p1",
						}
					} else {
						args = append(append([]string{}, baseArgs...), nc.extra...)
					}
					code, stdout, stderr := runBin(b.path, args)
					if code != 2 {
						t.Fatalf("expected exit 2, got %d (stdout=%q stderr=%q)", code, stdout, stderr)
					}
					if _, serr := os.Stat(markerFile); !os.IsNotExist(serr) {
						raw, _ := os.ReadFile(markerFile)
						t.Fatalf("UA-01 VIOLATION: Python was spawned on %s/%s/%s! args=%s", b.name, sub, nc.label, string(raw))
					}
					if b.wantDeprecated && !strings.Contains(stderr, "deprecated") {
						t.Fatalf("ar-v6 missing deprecation warning on stderr: %q", stderr)
					}
				})
			}

			// Positive case: valid Ed25519 clearance succeeds and locks --verifier-bin to self.
			t.Run(b.name+"/"+sub+"/pos/valid_clearance", func(t *testing.T) {
				args := append(append([]string{}, baseArgs...), validAuthArgs...)
				code, stdout, stderr := runBin(b.path, args)
				if code != 0 {
					t.Fatalf("expected exit 0 with valid clearance, got %d (stdout=%q stderr=%q)", code, stdout, stderr)
				}
				rawMarker, err := os.ReadFile(markerFile)
				if err != nil {
					t.Fatalf("expected Python canary to run with valid clearance: %v", err)
				}
				if !strings.Contains(string(rawMarker), b.path) {
					t.Fatalf("expected locked --verifier-bin=%s in Python args, got %q", b.path, string(rawMarker))
				}
				if b.wantDeprecated && !strings.Contains(stderr, "deprecated") {
					t.Fatalf("ar-v6 missing deprecation warning on stderr: %q", stderr)
				}
			})
		}

		// Publish with archive_replay receipt MUST fail closed BEFORE spawning Python
		// both when --target is omitted AND when --target is explicitly supplied (P2-1).
		for _, tc := range []struct {
			name  string
			extra []string
		}{
			{"archive_receipt_outcome", []string{"--receipt", archiveReceipt}},
			{"archive_receipt_with_explicit_target", []string{"--target", "ok_t", "--receipt", archiveReceipt}},
			{"target_disagrees_with_receipt", []string{"--target", "other_t", "--receipt", validReceipt}},
		} {
			t.Run(b.name+"/publish/neg/"+tc.name, func(t *testing.T) {
				args := append([]string{
					"publish",
					"--challenge", chal,
					"--solution", sol,
					"--out", filepath.Join(fixDir, "out_"+tc.name),
				}, tc.extra...)
				args = append(args, validAuthArgs...)
				code, _, stderr := runBin(b.path, args)
				if code != 2 {
					t.Fatalf("expected exit 2 for %s, got %d (stderr=%q)", tc.name, code, stderr)
				}
				if _, serr := os.Stat(markerFile); !os.IsNotExist(serr) {
					t.Fatalf("Python was spawned despite %s", tc.name)
				}
			})
		}

		// Publish receipt-only (omitting --target) with valid clearance succeeds.
		t.Run(b.name+"/publish/pos/receipt_only_valid_clearance", func(t *testing.T) {
			args := append([]string{
				"publish",
				"--challenge", chal,
				"--solution", sol,
				"--receipt", validReceipt,
				"--out", filepath.Join(fixDir, "out_rec_pos"),
			}, validAuthArgs...)
			code, _, stderr := runBin(b.path, args)
			if code != 0 {
				t.Fatalf("expected exit 0 for receipt-only publish with valid clearance, got %d (stderr=%q)", code, stderr)
			}
			if _, serr := os.Stat(markerFile); serr != nil {
				t.Fatalf("expected Python canary to run: %v", serr)
			}
		})
	}
}

func writeStubScript(t *testing.T, dir, name, body string) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, []byte("#!/bin/sh\n"+body+"\n"), 0o700); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestInProcessPublishCompressRepairHandlers(t *testing.T) {
	tmp := t.TempDir()
	chal := filepath.Join(tmp, "Challenge.lean")
	sol := filepath.Join(tmp, "Solution.lean")
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(sol, []byte("import Challenge\ntheorem ok_t : 1 = 1 := rfl\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	validReceipt := filepath.Join(tmp, "receipt.json")
	if err := os.WriteFile(validReceipt, []byte(`{"status":"verified","target_decl":"ok_t"}`), 0o600); err != nil {
		t.Fatal(err)
	}
	archiveReceipt := filepath.Join(tmp, "archive_receipt.json")
	if err := os.WriteFile(archiveReceipt, []byte(`{"status":"verified","outcome":"archive_replay","target_decl":"ok_t"}`), 0o600); err != nil {
		t.Fatal(err)
	}
	badJSONReceipt := filepath.Join(tmp, "bad.json")
	if err := os.WriteFile(badJSONReceipt, []byte(`{not-json`), 0o600); err != nil {
		t.Fatal(err)
	}
	emptyTargetReceipt := filepath.Join(tmp, "notarget.json")
	if err := os.WriteFile(emptyTargetReceipt, []byte(`{"status":"verified"}`), 0o600); err != nil {
		t.Fatal(err)
	}
	symlinkReceipt := filepath.Join(tmp, "link_receipt.json")
	if err := os.Symlink(validReceipt, symlinkReceipt); err != nil {
		t.Fatal(err)
	}

	stubPy := writeStubScript(t, tmp, "stub_py.sh", `case "$*" in
  *engine.v6.publish.publisher*) printf '{"published":true}\n' ;;
  *engine.v6.compressor*) printf '{"verified":true,"target_decl":"ok_t"}\n' ;;
  *engine.v6.apollo_cascade*) printf '{"compiled_ok":true,"sandbox_enforced":true,"input_file":"%s"}\n' "$*" ;;
  *) printf '{"ok":true}\n' ;;
esac`)
	failPy := writeStubScript(t, tmp, "fail_py.sh", `printf 'stub error\n' >&2; exit 1`)
	unverifiedPy := writeStubScript(t, tmp, "unverified_py.sh", `printf '{"verified":false,"compiled_ok":false,"sandbox_enforced":true}\n'`)
	fakeVBin := writeStubScript(t, tmp, "fake_vbin.sh", `exit 0`)

	validReq := testkeys.Lean(t, chal, "ok_t", "inproc-valid")
	validArgs := validReq.Config.VerifyArgs(validReq.Track, validReq.ProblemID)

	// Receipt parser and publish target resolution matrix
	if _, err := resolvePublishTarget("", ""); err == nil {
		t.Fatal("expected error when both target and receipt empty")
	}
	if got, err := resolvePublishTarget("ok_t", ""); err != nil || got != "ok_t" {
		t.Fatalf("resolvePublishTarget explicit: got=%q err=%v", got, err)
	}
	if got, err := resolvePublishTarget("ok_t", validReceipt); err != nil || got != "ok_t" {
		t.Fatalf("resolvePublishTarget matching receipt: got=%q err=%v", got, err)
	}
	for _, bad := range []string{archiveReceipt, badJSONReceipt, emptyTargetReceipt, symlinkReceipt, filepath.Join(tmp, "missing.json"), tmp} {
		if _, err := readReceiptTargetDecl(bad); err == nil {
			t.Fatalf("readReceiptTargetDecl(%s) unexpectedly succeeded", bad)
		}
	}
	if _, err := resolvePublishTarget("other_t", validReceipt); err == nil {
		t.Fatal("expected mismatch error")
	}

	// buildPublishPythonArgs covers all optional flags
	pyArgs := buildPublishPythonArgs(publishFlags{
		challenge:     chal,
		solution:      sol,
		title:         "Test Title",
		out:           filepath.Join(tmp, "pub_out"),
		receipt:       validReceipt,
		target:        "ok_t",
		challengeDecl: "Challenge.ok_t",
		telDB:         filepath.Join(tmp, "tel.db"),
		evoLog:        filepath.Join(tmp, "evo.json"),
		screenshot:    true,
	}, fakeVBin)
	joined := strings.Join(pyArgs, " ")
	for _, want := range []string{"--receipt", "--target ok_t", "--challenge-decl Challenge.ok_t", "--telemetry-db", "--evolution-log", "--screenshot"} {
		if !strings.Contains(joined, want) {
			t.Fatalf("buildPublishPythonArgs missing %q in %q", want, joined)
		}
	}
	if absOrKeep("") != "" {
		t.Fatal("absOrKeep empty must return empty")
	}

	// lockedVerifierExecutable & resolvePublishRuntime default path
	if _, err := lockedVerifierExecutable(""); err != nil {
		t.Fatalf("lockedVerifierExecutable self: %v", err)
	}
	if _, err := lockedVerifierExecutable(filepath.Join(tmp, "no-such-bin")); err == nil {
		t.Fatal("expected missing verifier binary error")
	}
	if rRoot, pBin, err := resolvePublishRuntime(runConfig{}); err != nil || rRoot == "" || pBin == "" {
		t.Fatalf("resolvePublishRuntime default: root=%q py=%q err=%v", rRoot, pBin, err)
	}
	if _, pBin, err := resolvePublishRuntime(runConfig{pythonBin: stubPy}); err != nil || pBin != stubPy {
		t.Fatalf("resolvePublishRuntime override python: py=%q err=%v", pBin, err)
	}

	// In-process cmdPublish positive + failure paths
	var outBuf, errBuf bytes.Buffer
	pubArgs := append([]string{
		"publish", "--challenge", chal, "--solution", sol,
		"--receipt", validReceipt, "--out", filepath.Join(tmp, "pub1"),
		"--telemetry-db", filepath.Join(tmp, "tel.db"),
		"--evolution-log", filepath.Join(tmp, "evo.json"),
		"--screenshot",
	}, validArgs...)
	code, err := runWithConfig(t.Context(), pubArgs, runConfig{
		stdout: &outBuf, stderr: &errBuf,
		pythonBin: stubPy, verifierBin: fakeVBin, repoRoot: tmp,
	})
	if code != 0 || err != nil || !strings.Contains(outBuf.String(), `"published":true`) {
		t.Fatalf("in-process publish failed: code=%d err=%v out=%q", code, err, outBuf.String())
	}

	for _, badPub := range [][]string{
		{"publish", "--unknown-flag"},
		{"publish", "positional"},
		{"publish", "--challenge", chal},
		{"publish", "--challenge", chal, "--solution", sol, "--out", tmp, "--target", "ok_t", "--domain", "general-math"},
		append([]string{"publish", "--challenge", chal, "--solution", sol, "--out", tmp, "--receipt", archiveReceipt}, validArgs...),
	} {
		outBuf.Reset()
		errBuf.Reset()
		if c, _ := runWithConfig(t.Context(), badPub, runConfig{stdout: &outBuf, stderr: &errBuf}); c != 2 {
			t.Fatalf("bad publish %v: code=%d want 2", badPub, c)
		}
	}
	outBuf.Reset()
	if c, e := runWithConfig(t.Context(), pubArgs, runConfig{
		stdout: &outBuf, stderr: &errBuf, pythonBin: failPy, verifierBin: fakeVBin, repoRoot: tmp,
	}); c != 1 || e == nil {
		t.Fatalf("expected publish subprocess failure code=1, got code=%d err=%v", c, e)
	}
	if c, e := runWithConfig(t.Context(), pubArgs, runConfig{
		stdout: &outBuf, stderr: &errBuf, pythonBin: stubPy, verifierBin: filepath.Join(tmp, "missing"), repoRoot: tmp,
	}); c != 1 || e == nil {
		t.Fatalf("expected missing verifierBin failure code=1, got code=%d err=%v", c, e)
	}

	// Archive replay clearance rejected by authorizeCompress and authorizePublish
	archK := testkeys.New(t)
	snap, err := novelty.ResolveTargetSnapshot(chal, novelty.Lean)
	if err != nil {
		t.Fatal(err)
	}
	archPath := filepath.Join(tmp, "arch_v3.json")
	am := novelty.ArchiveManifest{
		SchemaVersion: 3,
		Entries:       []novelty.ArchiveEntry{{ChallengeSHA256: snap.Digest(), TargetDecl: "ok_t"}},
	}
	testkeys.Write(t, archPath, novelty.ArchiveEnvelope{
		Manifest:  am,
		Signature: testkeys.SignArchive(archK.Priv["owner"], am),
	})
	archCfg := archK.Config
	archCfg.ClearancePath = ""
	archCfg.ReplayArchive = true
	archCfg.ArchiveManifest = archPath
	if err := authorizePublish(t.Context(), publishFlags{
		config: archCfg, track: "track0", problemID: "arch",
		challenge: chal, target: "ok_t",
	}); err == nil {
		t.Fatal("authorizePublish accepted archive replay clearance")
	}
	if err := authorizeCompress(t.Context(), compressFlags{
		config: archCfg, track: "track0", problemID: "arch",
		challenge: chal, target: "ok_t",
	}); err == nil {
		t.Fatal("authorizeCompress accepted archive replay clearance")
	}

	// In-process cmdCompress positive + unverified + failure paths
	compArgs := append([]string{
		"compress", "--challenge", chal, "--solution", sol,
		"--target", "ok_t", "--out", filepath.Join(tmp, "comp_out"),
	}, validArgs...)
	outBuf.Reset()
	if c, e := runWithConfig(t.Context(), compArgs, runConfig{
		stdout: &outBuf, stderr: &errBuf, pythonBin: stubPy, verifierBin: fakeVBin,
	}); c != 0 || e != nil {
		t.Fatalf("in-process compress failed: code=%d err=%v out=%q", c, e, outBuf.String())
	}
	outBuf.Reset()
	if c, e := runWithConfig(t.Context(), compArgs, runConfig{
		stdout: &outBuf, stderr: &errBuf, pythonBin: unverifiedPy, verifierBin: fakeVBin,
	}); c != 1 || e != nil {
		t.Fatalf("unverified compress expected code=1 err=nil, got code=%d err=%v", c, e)
	}
	outBuf.Reset()
	if c, e := runWithConfig(t.Context(), compArgs, runConfig{
		stdout: &outBuf, stderr: &errBuf, pythonBin: failPy, verifierBin: fakeVBin,
	}); c != 1 || e == nil {
		t.Fatalf("failing compress expected code=1 err!=nil, got code=%d err=%v", c, e)
	}
	for _, badComp := range [][]string{
		{"compress", "--unknown"},
		{"compress", "pos"},
		{"compress", "--challenge", chal},
		{"compress", "--challenge", chal, "--solution", sol, "--target", "ok_t", "--out", tmp, "--domain", "general-math"},
	} {
		if c, _ := runWithConfig(t.Context(), badComp, runConfig{stdout: &outBuf, stderr: &errBuf}); c != 2 {
			t.Fatalf("bad compress %v: code=%d want 2", badComp, c)
		}
	}

	// In-process cmdRepair positive + uncompiled + error paths
	repArgs := append([]string{
		"repair", "--file", chal, "--target", "ok_t", "--out", filepath.Join(tmp, "repaired.lean"),
	}, validArgs...)
	outBuf.Reset()
	if c, e := runWithConfig(t.Context(), repArgs, runConfig{
		stdout: &outBuf, stderr: &errBuf, pythonBin: stubPy,
	}); c != 0 || e != nil {
		t.Fatalf("in-process repair failed: code=%d err=%v out=%q", c, e, outBuf.String())
	}
	outBuf.Reset()
	if c, e := runWithConfig(t.Context(), repArgs, runConfig{
		stdout: &outBuf, stderr: &errBuf, pythonBin: unverifiedPy,
	}); c != 1 || e != nil {
		t.Fatalf("uncompiled repair expected code=1 err=nil, got code=%d err=%v", c, e)
	}
	for _, badRep := range [][]string{
		{"repair", "--unknown"},
		{"repair", "pos"},
		{"repair", "--file", chal},
		{"repair", "--file", chal, "--out", filepath.Join(tmp, "r.lean"), "--domain", "general-math"},
	} {
		if c, _ := runWithConfig(t.Context(), badRep, runConfig{stdout: &outBuf, stderr: &errBuf}); c != 2 {
			t.Fatalf("bad repair %v: code=%d want 2", badRep, c)
		}
	}
}

func TestInProcessScreenToolsAndCandidateDB(t *testing.T) {
	tmp := t.TempDir()
	var out, errBuf bytes.Buffer

	// Dispatch edge cases (nil writers, unknown subcommand, version flags)
	if c, e := runWithConfig(t.Context(), nil, runConfig{}); c != 0 || e != nil {
		t.Fatalf("nil args/writers: code=%d err=%v", c, e)
	}
	if c, e := runWithConfig(t.Context(), []string{"no-such-cmd"}, runConfig{stdout: &out, stderr: &errBuf}); c != 2 || e == nil {
		t.Fatalf("unknown cmd: code=%d err=%v", c, e)
	}
	if c, _ := runWithConfig(t.Context(), []string{"version", "extra"}, runConfig{stdout: &out, stderr: &errBuf}); c != 2 {
		t.Fatalf("version extra: code=%d want 2", c)
	}
	if c, _ := runWithConfig(t.Context(), []string{"version", "--offline"}, runConfig{stdout: &out, stderr: &errBuf}); c != 0 {
		t.Fatalf("version --offline: code=%d want 0", c)
	}

	// Track subcommands
	for _, tc := range []struct {
		args []string
		want int
	}{
		{[]string{"track"}, 2},
		{[]string{"track", "unknown"}, 2},
		{[]string{"track", "check-dup"}, 2},
		{[]string{"track", "check-dup", "wowii-conj-402"}, 2},
		{[]string{"track", "list"}, 0},
		{[]string{"track", "list", "--json"}, 0},
		{[]string{"track", "list", "extra"}, 2},
	} {
		out.Reset()
		errBuf.Reset()
		if c, _ := runWithConfig(t.Context(), tc.args, runConfig{stdout: &out, stderr: &errBuf}); c != tc.want {
			t.Fatalf("%v: code=%d want %d (out=%q err=%q)", tc.args, c, tc.want, out.String(), errBuf.String())
		}
	}

	// Telemetry report & stats & table-check & explore
	db := filepath.Join(tmp, "ledger.db")
	if c, e := runWithConfig(t.Context(), []string{
		"telemetry", "log", "--db", db, "--run-id", "r1", "--track", "track1", "--problem-id", "p1", "--stage", "note",
	}, runConfig{stdout: &out, stderr: &errBuf}); c != 0 || e != nil {
		t.Fatalf("telemetry log: code=%d err=%v", c, e)
	}
	htmlRep := filepath.Join(tmp, "tel.html")
	for _, tc := range []struct {
		args []string
		want int
	}{
		{[]string{"telemetry"}, 2},
		{[]string{"telemetry", "bad"}, 2},
		{[]string{"telemetry", "report", "--db", db}, 0},
		{[]string{"telemetry", "report", "--db", db, "--json", "--html", htmlRep}, 0},
		{[]string{"telemetry", "report", "--db", db, "--html", db}, 1},
		{[]string{"telemetry", "report", "--db", db, "extra"}, 2},
		{[]string{"stats", "--db", db}, 0},
		{[]string{"stats", "--db", db, "--json", "--markdown", filepath.Join(tmp, "s.md"), "--html", filepath.Join(tmp, "s.html"), "--svg", filepath.Join(tmp, "s.svg")}, 0},
		{[]string{"stats", "--db", db, "--html", db}, 1},
		{[]string{"stats", "--db", db, "extra"}, 1},
		{[]string{"explore"}, 1},
		{[]string{"explore", "--dir", filepath.Join(tmp, "missing"), "--out", filepath.Join(tmp, "out.html")}, 1},
		{[]string{"table-check", "extra"}, 1},
		{[]string{"table-check", "--tex", filepath.Join(tmp, "missing.tex")}, 1},
	} {
		out.Reset()
		errBuf.Reset()
		if c, _ := runWithConfig(t.Context(), tc.args, runConfig{stdout: &out, stderr: &errBuf}); c != tc.want {
			t.Fatalf("%v: code=%d want %d (err=%q)", tc.args, c, tc.want, errBuf.String())
		}
	}
	repoRoot, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	out.Reset()
	if c, e := runWithConfig(t.Context(), []string{
		"table-check", "--producer", "star-convex",
		"--tex", filepath.Join(repoRoot, "internal/tablecheck/testdata/star_convex_p3.tex"),
		"--label", "tab:pep",
	}, runConfig{stdout: &out, stderr: &errBuf}); c != 0 || e != nil {
		t.Fatalf("table-check valid failed: code=%d err=%v", c, e)
	}

	// Novelty-check helpers: classifyNoveltyExit, manifest loading, recheck error, flag guards
	for _, tc := range []struct {
		state   string
		hasVote bool
		wantV   novelty.Status
		wantC   int
	}{
		{"DUPLICATE", false, novelty.Duplicate, 2},
		{"WEAKER_BOUND", false, novelty.Weaker, 2},
		{novelty.Incomplete, false, novelty.Manual, 2},
		{novelty.NoHits, false, novelty.Manual, 2},
		{novelty.NoHits, true, novelty.Pass, 0},
	} {
		var b novelty.ClearanceBundle
		if tc.hasVote {
			b.VoteSignature = []byte{1}
		}
		v, code := classifyNoveltyExit(novelty.Report{State: tc.state}, b)
		if v.Verdict != tc.wantV || code != tc.wantC {
			t.Fatalf("classifyNoveltyExit(%q,%v) = (%q,%d), want (%q,%d)", tc.state, tc.hasVote, v.Verdict, code, tc.wantV, tc.wantC)
		}
	}
	manifestPath := filepath.Join(tmp, "manifest.json")
	m := novelty.CandidateManifest{
		SchemaVersion:     "ar.candidate.v2",
		ProblemID:         "m-prob-1",
		Title:             "Synthetic Manifest",
		Statement:         "synthetic private claim",
		Track:             "track1",
		DomainProfile:     "bsu-control",
		ExecutionKind:     novelty.Lean,
		TargetDecl:        "ok_t",
		ChallengeSHA256:   strings.Repeat("a", 64),
		CanonicalParams:   map[string]any{},
		PublicSearchTerms: []string{"robust control"},
	}
	rawM, err := novelty.Canonical(m)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(manifestPath, rawM, 0o600); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	if c, e := runWithConfig(t.Context(), []string{"novelty-check", "--db", db, "--offline", "--manifest", manifestPath}, runConfig{stdout: &out, stderr: &errBuf}); c != 2 || e != nil {
		t.Fatalf("novelty-check --manifest offline: code=%d err=%v", c, e)
	}
	for _, badNC := range [][]string{
		{"novelty-check", "--db", db, "--manifest", manifestPath, "extra-pos"},
		{"novelty-check", "--db", db, "--recheck", filepath.Join(tmp, "missing-bundle.json")},
		{"novelty-check", "--db", db, "--domain", "general-math"},
		{"novelty-check", "--db", db, "--track", "--offline", "claim"},
		{"novelty-check", "--db", db, "--track=--offline", "claim"},
		{"novelty-check", "--db", db, "--bound", "-5", "--offline", "--domain", "general-math", "claim"},
	} {
		out.Reset()
		c, _ := runWithConfig(t.Context(), badNC, runConfig{stdout: &out, stderr: &errBuf})
		if badNC[len(badNC)-1] == "claim" && badNC[3] == "--bound" {
			if c != 2 {
				t.Fatalf("negative bound %v: code=%d want 2", badNC, c)
			}
		} else if c != 1 {
			t.Fatalf("bad novelty-check %v: code=%d want 1", badNC, c)
		}
	}

	// Candidate-DB verify flow: blocked weaker claim, standard verified claim, archive replay claim
	chal := filepath.Join(tmp, "Challenge.lean")
	solDir := filepath.Join(tmp, "Solution")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	solFile := filepath.Join(solDir, "Main.lean")
	if err := os.WriteFile(solFile, []byte("import Challenge\ntheorem ok_t : 1 = 1 := rfl\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	candDB := filepath.Join(tmp, "cand.db")

	// Path overlap & hardlink rejection
	hardlinkOut := filepath.Join(tmp, "hl.json")
	if err := os.Link(solFile, hardlinkOut); err != nil {
		t.Fatal(err)
	}
	if err := ensureDisjointPath(hardlinkOut, solDir); err == nil {
		t.Fatal("ensureDisjointPath allowed hardlink to solution file")
	}
	if err := ensureDisjointPath(solFile, solDir); err == nil {
		t.Fatal("ensureDisjointPath allowed path inside solution dir")
	}

	// 1. Blocked gate with Layer 1 weaker bound
	out.Reset()
	if c, e := runWithConfig(t.Context(), []string{
		"verify", "--db", candDB, "--domain", "general-math",
		"--challenge", chal, "--solution", solDir, "--target", "ok_t",
		"--problem-id", "tau_6", "--bound", "77", "--direction", "upper",
	}, runConfig{stdout: &out, stderr: &errBuf}); c != 2 || e != nil {
		t.Fatalf("blocked verify with candDB: code=%d err=%v out=%q", c, e, out.String())
	}

	// Direct verify missing clearance & bad usage validation
	for _, badVer := range [][]string{
		{"verify", "--challenge", chal, "--solution", solDir, "--target", "ok_t", "--tokens-in", "-1"},
		{"verify", "--challenge", chal, "--solution", solDir, "--target", "ok_t", "--problem-id", "p1", "extra"},
		{"verify", "--challenge", chal, "--solution", solDir, "--target", "ok_t", "pos", "--offline"},
		{"verify", "--challenge", chal, "--solution", solDir, "--target", "ok_t", "--receipt", solFile},
		{"verify", "--db", candDB, "--challenge", chal, "--solution", solDir, "--target", "ok_t", "--domain", "general-math"},
	} {
		out.Reset()
		if c, _ := runWithConfig(t.Context(), badVer, runConfig{stdout: &out, stderr: &errBuf}); c == 0 {
			t.Fatalf("bad verify %v unexpectedly succeeded", badVer)
		}
	}
	if isVerifiedReceipt(verifier.Receipt{Status: "rejected"}) {
		t.Fatal("rejected receipt cannot be verified")
	}

	// writeBundleExclusive, executeNoveltySweep (--out path), runNoveltyRecheck
	bundleOut := filepath.Join(tmp, "saved_bundle.json")
	if err := writeBundleExclusive(bundleOut, novelty.ClearanceBundle{}); err != nil {
		t.Fatalf("writeBundleExclusive fresh: %v", err)
	}
	if err := writeBundleExclusive(bundleOut, novelty.ClearanceBundle{}); err == nil {
		t.Fatal("writeBundleExclusive overwrote existing file")
	}
	out.Reset()
	if c, e := runWithConfig(t.Context(), []string{
		"novelty-check", "--db", db, "--offline", "--domain", "general-math",
		"--out", filepath.Join(tmp, "sweep_out.json"), "sweep-signing-fail",
	}, runConfig{stdout: &out, stderr: &errBuf}); c != 1 || e == nil {
		t.Fatalf("expected signing sweep without policy to fail: code=%d err=%v", c, e)
	}
	if c, e := runNoveltyRecheck(t.Context(), &noveltyCheckOpts{recheck: filepath.Join(tmp, "no-bundle.json")}, novelty.Policy{}, &out); c != 1 || e == nil {
		t.Fatalf("expected missing bundle recheck error: code=%d err=%v", c, e)
	}
	recheckBundlePath := filepath.Join(tmp, "recheck_valid_bundle.json")
	kRec := testkeys.New(t)
	recReq := novelty.Request{Config: kRec.Config, Path: chal, Kind: novelty.Lean, TargetDecl: "ok_t", Track: "track0", ProblemID: "recheck-p"}
	recBundle := kRec.Issue(t, recReq)
	testkeys.Write(t, recheckBundlePath, recBundle)
	out.Reset()
	if c, e := runWithConfig(t.Context(), []string{
		"novelty-check", "--db", db, "--offline", "--recheck", recheckBundlePath,
	}, runConfig{stdout: &out, stderr: &errBuf}); c != 1 || e == nil {
		t.Fatalf("expected offline recheck without policy to fail: code=%d err=%v", c, e)
	}
}
