package proof

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

const typedStatement = "∀ (x₁ : ℝ) (y : ℤ), 0 ≤ x₁ → y ≠ 0 → ¬ (√x₁ < |x₁|) ∧ max y 0 ≥ min 0 y"
const typedDigest = "2d6f5a58c8b84a96c1005b66b928760d026c4eab0a96b8bd7921a0157c5d87c5"

func checkSpec(statement string) SubLemmaCheckSpec {
	return SubLemmaCheckSpec{SchemaVersion: SubLemmaCheckSchema, StatementRef: StatementRef{NodeID: "helper", NodeRevision: 1, LeanStatementSHA256: digest([]byte(statement))}, LeanStatement: statement, Kind: "auto"}
}

func TestLeanToFalsifyIR(t *testing.T) {
	ir, err := TranslateLeanStatement(typedStatement)
	must(t, err)
	if ir.SHA256() != typedDigest || len(ir.Assumptions) != 2 || ir.Conclusion.Op != "∧" || ir.Variables[1].Sort != "Int" {
		t.Fatal("wire IR drift", ir.SHA256(), string(canonical(t, ir)))
	}
	for _, s := range []string{"∀ x : ℝ, x >= 0 -> x < 0", "∀ (x y : ℤ), -x^2 < y ∨ x / 2 = y", "∀ n : ℕ, n - 1 < n", "∀ x : ℝ, min x 2 ≤ max x 2", "False"} {
		ir, err = TranslateLeanStatement(s)
		must(t, err)
		if !hashes(ir.SHA256()) {
			t.Fatalf("invalid digest: %s", s)
		}
	}
	for _, s := range []string{"∀ x : ℤ, x = y", "∀ x : ℝ, Real.sqrtx ≤ 0", "∀ x : Sum ℤ ℕ, x = x", "Function.Injective f", "∀ f : ℝ → ℝ, f 1 = 2", "∀ (x x : ℝ), x = 1", "∀ x : ℝ, x--1 = 0", "∀ n : ℕ, -n < 0", "∀ x : ℤ, x ^ x = x", "1 = 2 = 3", "1 = 2; #eval", "__import__('os')", "1 = 1 )", "∀ x : ℝ, x", strings.Repeat("¬", 99) + "False"} {
		if _, err := TranslateLeanStatement(s); !errors.Is(err, ErrUnsupportedStatement) {
			t.Errorf("accepted %q: %v", s, err)
		}
	}
}

func TestSMTCoreSymbols(t *testing.T) {
	ir, err := TranslateLeanStatement("∀ (distinct xor : ℤ), distinct < xor")
	must(t, err)
	if got := ir.Conclusion.smt(); got != "(< |distinct| |xor|)" {
		t.Fatal(got)
	}
}

func TestExactModelBinding(t *testing.T) {
	s := checkSpec("∀ x : ℝ, x ≥ 0 → x ^ 2 ≥ 0")
	s.Kind = "smt2_structured"
	s.Variables = []SolverVariable{{Name: "x", Sort: "Real"}}
	s.Assumptions = []string{"(>= x 0)"}
	s.Conclusion = "x**2 >= 0"
	s.SMT2Conclusion = "(>= (^ x 2) 0)"
	ir, err := TranslateSubLemma(s)
	must(t, err)
	if ir.Conclusion.smt() != s.SMT2Conclusion {
		t.Fatal(ir.Conclusion.smt())
	}
	for _, mutate := range []func(*SubLemmaCheckSpec){
		func(s *SubLemmaCheckSpec) { s.Conclusion = "x**2 < 0" },
		func(s *SubLemmaCheckSpec) { s.Conclusion = "x**2 >= y" },
		func(s *SubLemmaCheckSpec) { s.Assumptions = nil },
		func(s *SubLemmaCheckSpec) { s.Assumptions = []string{"x > 0"} },
		func(s *SubLemmaCheckSpec) { s.Variables = []SolverVariable{{Name: "x", Sort: "Int"}} },
		func(s *SubLemmaCheckSpec) { s.SMT2Conclusion = "(not (>= (^ x 2) 0))" },
		func(s *SubLemmaCheckSpec) { s.SMT2Conclusion += " (assert false)" },
		func(s *SubLemmaCheckSpec) { s.Kind = "unsupported_abstract" },
	} {
		bad := s
		mutate(&bad)
		if _, err := TranslateSubLemma(bad); !errors.Is(err, ErrTranslationMismatch) {
			t.Fatalf("accepted model override %+v", bad)
		}
	}
	s.LeanStatement = "False"
	if _, err := TranslateSubLemma(s); !errors.Is(err, ErrInvalid) {
		t.Fatal("unbound Lean statement")
	}
}

func TestSolverBridgeRejectsFalseAuthority(t *testing.T) {
	s := checkSpec("∀ n : ℕ, n - 1 < n")
	ir, err := TranslateSubLemma(s)
	must(t, err)
	valid := solverResult{Verdict: "falsified", IRSHA256: ir.SHA256(), SolverBackend: "z3", Witness: map[string]string{"n": "0"}, WitnessReplayed: true}
	for _, tc := range []struct {
		want   string
		change func(*SubLemmaCheckSpec, *solverResult)
	}{
		{"falsified", func(*SubLemmaCheckSpec, *solverResult) {}},
		{"inconclusive_unreplayed", func(_ *SubLemmaCheckSpec, r *solverResult) { r.WitnessReplayed = false }},
		{"inconclusive_unreplayed", func(_ *SubLemmaCheckSpec, r *solverResult) { r.Witness = map[string]string{"n": "-1"} }},
		{"inconclusive_unreplayed", func(_ *SubLemmaCheckSpec, r *solverResult) { r.Witness = map[string]string{} }},
		{"inconclusive_translation_mismatch", func(_ *SubLemmaCheckSpec, r *solverResult) { r.IRSHA256 = digest(nil) }},
		{"inconclusive_translation_mismatch", func(s *SubLemmaCheckSpec, _ *solverResult) { s.Conclusion = "n - 1 ≥ n" }},
		{"inconclusive_unsupported", func(s *SubLemmaCheckSpec, _ *solverResult) { *s = checkSpec("Function.Injective f") }},
		{"inconclusive_empty_domain", func(s *SubLemmaCheckSpec, r *solverResult) {
			s.Kind = "finite_grid"
			s.Variables = []SolverVariable{{Name: "n", Sort: "Nat"}}
			r.SolverBackend = s.Kind
		}},
	} {
		candidate, result := s, valid
		tc.change(&candidate, &result)
		got, err := (Falsifier{}).check(t.Context(), "b02", candidate, func(_ context.Context, raw []byte) ([]byte, error) {
			var decoded SubLemmaCheckSpec
			must(t, Decode(raw, &decoded))
			return canonical(t, result), nil
		})
		must(t, err)
		if got.Verdict != tc.want || got.StatementRef != candidate.StatementRef || !got.SandboxEnforced || got.WitnessReplayed != (tc.want == "falsified") {
			t.Fatalf("want %s: %+v", tc.want, got)
		}
	}
}

func TestSolverResourceReceipts(t *testing.T) {
	// Exercise the real status decoder and process exit, even in offline CI
	// where nested namespaces are unavailable. A status-less exit is not proof.
	const monitor = `
if [ "$1" != missing ]; then
  printf '{"child-pid":%s,"pid-namespace":42,"net-namespace":43}\n' "$$" >&3
  printf '{"exit-code":%s}\n' "$1" >&3
fi
exit "$2"`
	for _, tc := range []struct {
		receipt, code     string
		deadline, timeout bool
	}{
		{"152", "152", false, true}, {"137", "137", false, true}, {"134", "134", false, true},
		{"1", "1", true, true}, {"1", "1", false, false}, {"missing", "137", false, false},
		{"134", "137", false, false},
	} {
		got, err := (Falsifier{}).check(t.Context(), "b01", checkSpec("False"), func(ctx context.Context, _ []byte) ([]byte, error) {
			cmd := exec.CommandContext(ctx, "/bin/sh", "-c", monitor, "monitor", tc.receipt, tc.code)
			p, err := startDomain(cmd, &domainBinds{})
			must(t, err)
			err = p.wait()
			if tc.deadline {
				var cancel context.CancelFunc
				ctx, cancel = context.WithTimeout(ctx, 0)
				defer cancel()
			}
			return nil, p.outcome(ctx, err)
		})
		if tc.timeout {
			must(t, err)
			if got.Verdict != "inconclusive_timeout" || !got.SandboxEnforced || got.WitnessReplayed {
				t.Fatal(tc, got)
			}
		} else if err == nil {
			t.Fatal("unconfirmed resource exit accepted", tc, got)
		}
	}
}

func TestSolverLimitsAndRuntime(t *testing.T) {
	s := checkSpec("False")
	for _, d := range []time.Duration{-1, 15*time.Second + 1} {
		if _, err := (Falsifier{Timeout: d}).Check(t.Context(), "b01", s); !errors.Is(err, ErrInvalid) {
			t.Fatal("bad timeout", err)
		}
	}
	got, err := (Falsifier{Timeout: 10 * time.Millisecond}).check(t.Context(), "b01", s, func(ctx context.Context, _ []byte) ([]byte, error) { <-ctx.Done(); return nil, ctx.Err() })
	must(t, err)
	if got.Verdict != "inconclusive_timeout" || got.WitnessReplayed {
		t.Fatal(got)
	}
	args := solverArgs("4", "5", "6")
	for _, required := range []string{"--unshare-net", "--unshare-pid", "--die-with-parent", "--clearenv", "--ro-bind-fd", "/opt/venv-site", "PYTHONPATH", "--cpu=15:15", "--as=2147483648:2147483648", "/usr/bin/python3", "-B", "-s"} {
		if !slices.Contains(args, required) {
			t.Fatal("unsafe sandbox", args)
		}
	}
	if strings.Contains(strings.Join(args, " "), "--ro-bind / /") {
		t.Fatal("broad root bind")
	}
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	out := &toolOutput{remaining: toolLimit, cancel: cancel}
	_, err = (outputStream{out, true}).Write(make([]byte, toolLimit))
	must(t, err)
	_, err = (outputStream{out, false}).Write([]byte("!"))
	must(t, err)
	if !out.overflow || ctx.Err() == nil {
		t.Fatal("aggregate output not bounded")
	}
	base := t.TempDir()
	site := filepath.Join(base, ".venv/lib/python3.12/site-packages")
	must(t, os.MkdirAll(filepath.Dir(site), 0700))
	must(t, os.Symlink(t.TempDir(), site))
	if _, err := pinSite(base); err == nil {
		t.Fatal("aliased venv")
	}
}

// Exercise the installed dependencies as well when the host Lean checkout is
// provided. The offline suite above never needs either solver in its image.
func TestFalsifierRequiresTrustedRuntime(t *testing.T) {
	f := Falsifier{Runtime: ToolRuntime{RuntimeRoot: t.TempDir()}}
	if _, err := f.Check(t.Context(), "b01", checkSpec("False")); err == nil {
		t.Fatal("missing trusted runtime")
	}
	if root := os.Getenv("AR_V6_TEST_LEAN_ROOT"); root != "" {
		f := Falsifier{Runtime: ToolRuntime{RuntimeRoot: filepath.Dir(filepath.Dir(root))}}
		for _, script := range []string{"kill -XCPU $$", "kill -ABRT $$", "kill -KILL $$", "sleep 10"} {
			limit := Falsifier{Timeout: 2 * time.Second}
			got, err := limit.check(t.Context(), "b01", checkSpec("False"), func(ctx context.Context, _ []byte) ([]byte, error) {
				args := append(domainArgs(), "--", "/bin/sh", "-c", script)
				return runDomain(ctx, &domainBinds{}, args, nil)
			})
			must(t, err)
			if got.Verdict != "inconclusive_timeout" || !got.SandboxEnforced {
				t.Fatal(script, got)
			}
		}
		for _, kind := range []string{"smt2_structured", "sympy", "finite_grid"} {
			s := checkSpec(typedStatement)
			s.Kind = kind
			if kind == "finite_grid" {
				s.Variables = []SolverVariable{{"x₁", "Real", []string{"2"}}, {"y", "Int", []string{"1"}}}
			}
			r, err := f.Check(t.Context(), "b01", s)
			must(t, err)
			if r.Verdict != "falsified" || !r.SandboxEnforced || !r.WitnessReplayed || r.IRSHA256 != typedDigest {
				t.Fatal(r)
			}
			t.Logf("%s: %s (%dms)", r.SolverBackend, r.Verdict, r.ElapsedMS)
		}
	}
}
