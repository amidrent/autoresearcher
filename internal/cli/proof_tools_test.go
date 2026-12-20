package cli

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

func writeToolFile(t *testing.T, path string, b []byte) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, b, 0600); err != nil {
		t.Fatal(err)
	}
}

func TestCmdSublemmaFalsifyDiagnostics(t *testing.T) {
	var out bytes.Buffer
	path := filepath.Join(t.TempDir(), "input.json")
	statement := "∀ x : ℝ, x = 0"
	s := proof.SubLemmaCheckSpec{SchemaVersion: proof.SubLemmaCheckSchema, StatementRef: proof.StatementRef{NodeID: "n", NodeRevision: 1, LeanStatementSHA256: fmt.Sprintf("%x", sha256.Sum256([]byte(statement)))}, LeanStatement: statement, Kind: "plausible"}
	raw, err := novelty.Canonical(s)
	if err != nil {
		t.Fatal(err)
	}
	writeToolFile(t, path, raw)
	code, err := cmdSublemmaFalsify(t.Context(), []string{"--include-diagnostics", "--timeout", "30s", "--input", path}, runConfig{stdout: &out, stderr: io.Discard})
	var d proof.FalsifyDiagnostics
	if err != nil || code != 0 || novelty.Decode(out.Bytes(), &d) != nil || d.Screen.Validate() != nil || d.Screen.Verdict != "inconclusive_unsupported" || d.Screen.SolverBackend != "" || d.Replay != nil || len(d.Warnings) > 0 {
		t.Fatal(err, code, out.String())
	}
}

func TestCmdSublemmaFalsifyClosedInput(t *testing.T) {
	var out bytes.Buffer
	cfg := runConfig{stdout: &out, stderr: io.Discard}
	d := t.TempDir()
	path := filepath.Join(d, "check.json")
	s := proof.SubLemmaCheckSpec{SchemaVersion: proof.SubLemmaCheckSchema, StatementRef: proof.StatementRef{NodeID: "n", NodeRevision: 1, LeanStatementSHA256: fmt.Sprintf("%x", sha256.Sum256([]byte("False")))}, LeanStatement: "False", Kind: "auto"}
	raw, err := novelty.Canonical(s)
	if err != nil {
		t.Fatal(err)
	}
	writeToolFile(t, path, raw)
	if decoded, err := readSubLemmaCheck(path); err != nil || decoded.StatementRef != s.StatementRef {
		t.Fatal(decoded, err)
	}
	for _, args := range [][]string{{"--timeout", "31s"}, {"--timeout", "0"}, {"--branch-id", "../bad", "--input", path}, {"--python", "python3"}, {"--out", path}, {"--input", path, "extra"}} {
		if code, _ := cmdSublemmaFalsify(t.Context(), args, cfg); code != 2 || out.Len() != 0 {
			t.Fatal(args, code, out.String())
		}
	}
	for _, bad := range [][]byte{[]byte(`{}`), append([]byte(`{"witness_replayed":true,`), raw[1:]...), bytes.Replace(raw, []byte(`"False"`), []byte(`"True"`), 1), append(bytes.Clone(raw), raw...), bytes.Repeat([]byte(" "), 1<<20+1)} {
		writeToolFile(t, path, bad)
		if code, err := cmdSublemmaFalsify(t.Context(), []string{"--input", path}, cfg); code != 2 || err == nil || out.Len() != 0 {
			t.Fatal(code, err)
		}
	}
	writeToolFile(t, path, raw)
	alias := filepath.Join(d, "alias")
	if err = os.Symlink(path, alias); err != nil {
		t.Fatal(err)
	}
	if _, err = readSubLemmaCheck(alias); err == nil {
		t.Fatal("symlink followed")
	}
	cfg.repoRoot = t.TempDir()
	if code, err := cmdSublemmaFalsify(t.Context(), []string{"--input", path}, cfg); code != 2 || err == nil || out.Len() != 0 {
		t.Fatal("failed runtime preflight was accepted")
	}
	if os.Getenv("AR_V6_TEST_LEAN_ROOT") != "" {
		t.Run("installed_bwrap", func(t *testing.T) {
			writeToolFile(t, filepath.Join(cfg.repoRoot, "research/v6/do_not_duplicate_2026_12.json"), []byte("{}"))
			for _, name := range []string{"lean_to_falsify.py", "sublemma_falsifier.py"} {
				data, err := os.ReadFile(filepath.Join("../../engine/v6", name))
				if err != nil {
					t.Fatal(err)
				}
				writeToolFile(t, filepath.Join(cfg.repoRoot, "engine/v6", name), data)
			}
			if err := os.MkdirAll(filepath.Join(cfg.repoRoot, ".venv/lib/python3.12/site-packages"), 0700); err != nil {
				t.Fatal(err)
			}
			for _, name := range []string{"lean-toolchain", "lake-manifest.json"} {
				data, err := os.ReadFile(filepath.Join(os.Getenv("AR_V6_TEST_LEAN_ROOT"), name))
				if err != nil {
					t.Fatal(err)
				}
				writeToolFile(t, filepath.Join(cfg.repoRoot, "verification/lean", name), data)
			}
			s.Kind = "finite_grid"
			input, err := novelty.Canonical(s)
			if err != nil {
				t.Fatal(err)
			}
			writeToolFile(t, path, input)
			code, err := cmdSublemmaFalsify(t.Context(), []string{"--input", path, "--branch-id", "b01"}, cfg)
			var rec proof.SubLemmaScreenRecord
			if err != nil || code != 0 || proof.Decode(out.Bytes(), &rec) != nil || rec.BranchID != "b01" || rec.Verdict != "falsified" || !rec.WitnessReplayed || !rec.SandboxEnforced {
				t.Fatal(code, err, out.String())
			}
		})
	}
}

func TestCmdLoogleLocalOfflineBuildAndQuery(t *testing.T) {
	var out bytes.Buffer
	cfg := runConfig{stdout: &out, stderr: io.Discard}
	base, trust := t.TempDir(), t.TempDir()
	lean := filepath.Join(base, "verification/lean")
	elan := filepath.Join(base, ".elan")
	t.Setenv("ELAN_HOME", elan)
	rev := strings.Repeat("e", 40)
	writeToolFile(t, filepath.Join(lean, "lake-manifest.json"), []byte(`{"packages":[{"name":"mathlib","rev":"`+rev+`"}]}`))
	writeToolFile(t, filepath.Join(lean, "lean-toolchain"), []byte("test/lean:v1\n"))
	writeToolFile(t, filepath.Join(elan, "toolchains/test--lean---v1/src/lean/Init/Prelude.lean"), []byte("def List.map (f : α → β) : List α → List β := by sorry\n"))
	pkg := filepath.Join(lean, ".lake/packages/mathlib")
	writeToolFile(t, filepath.Join(pkg, ".git/HEAD"), []byte(rev))
	writeToolFile(t, filepath.Join(pkg, "Mathlib/Data/Example.lean"), []byte("lemma id (x : Nat) : x = x := rfl\n"))
	call := func(want int, args ...string) string {
		t.Helper()
		out.Reset()
		argv := append([]string{"--trust-dir", trust, "--lean-root", lean}, args...)
		code, err := cmdLoogleLocal(t.Context(), argv, cfg)
		if code != want || (code == 0) != (err == nil) {
			t.Fatal(args, code, err)
		}
		return out.String()
	}
	for _, args := range [][]string{nil, {"--build", "--query", "Nat"}, {"--limit", "101", "--query", "Nat"}, {"--query", "Nat"}, {"--build", "extra"}} {
		call(2, args...)
	}
	if got := call(0, "--build"); got != "{\"indexed\":2}\n" {
		t.Fatal(got)
	}
	writeToolFile(t, filepath.Join(lean, "lakefile.toml"), []byte(`name = "fixture"`))
	cfg.repoRoot = base
	out.Reset()
	if code, err := cmdLoogleLocal(t.Context(), []string{"--trust-dir", trust, "--query", "(?a → ?b) → List ?a → List ?b"}, cfg); err != nil || code != 0 || !strings.Contains(out.String(), "List.map") {
		t.Fatal("repo root ignored", code, err, out.String())
	}
	var hits []proof.LoogleHit
	if err := json.Unmarshal([]byte(call(0, "--query", "(?a → ?b) → List ?a → List ?b")), &hits); err != nil || len(hits) != 1 || hits[0].Name != "List.map" {
		t.Fatal(hits, err)
	}
	if got := call(0, "--query", "(?a → ?b) → List ?a → List ?a"); got != "[]\n" {
		t.Fatal(got)
	}
	writeToolFile(t, filepath.Join(lean, "lake-manifest.json"), []byte("{}"))
	call(2, "--query", "Nat")
}

type cliRoundTrip func(*http.Request) (*http.Response, error)

func (f cliRoundTrip) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

func TestCmdMathlibSemanticClosedFlags(t *testing.T) {
	var out bytes.Buffer
	cfg := runConfig{stdout: &out, stderr: io.Discard}
	trust := t.TempDir()
	for _, args := range [][]string{
		nil,
		{"--trust-dir", trust},
		{"--trust-dir", trust, "--provision-model", "--build"},
		{"--trust-dir", trust, "--build", "--query", "vector norm"},
		{"--trust-dir", trust, "--provision-model", "--query", "vector norm"},
		{"--trust-dir", trust, "--query", "vector norm", "--limit", "0"},
		{"--trust-dir", trust, "--query", "vector norm", "--limit", "51"},
		{"--trust-dir", trust, "--query", strings.Repeat("a", 1025)},
		{"--trust-dir", trust, "--build", "extra"},
		{"--trust-dir", trust, "--build", "--hybrid=false", "--bogus"},
		{"--query", "vector norm"},
	} {
		out.Reset()
		if code, err := cmdMathlibSemantic(t.Context(), args, cfg); code != 2 || err == nil || out.Len() != 0 {
			t.Fatalf("args %v: code=%d err=%v out=%q", args, code, err, out.String())
		}
	}
	cfg.transport = cliRoundTrip(func(r *http.Request) (*http.Response, error) {
		h := make(http.Header)
		h.Set("Location", "http://insecure.invalid/model")
		return &http.Response{StatusCode: 302, Body: io.NopCloser(strings.NewReader("")), Header: h, Request: r}, nil
	})
	out.Reset()
	if code, err := cmdMathlibSemantic(t.Context(), []string{"--trust-dir", trust, "--provision-model"}, cfg); code != 2 || err == nil || out.Len() != 0 {
		t.Fatalf("non-https redirect accepted: code=%d err=%v out=%q", code, err, out.String())
	}
}
