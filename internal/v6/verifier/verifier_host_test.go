//go:build host_lean

package verifier

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestRefutationKernel(t *testing.T) {
	for _, tc := range []struct {
		statement, proof string
		pass             bool
	}{
		{"∀ n : ℕ, n = 0", "by intro h; exact (by decide : ¬ ((1 : Nat) = 0)) (h 1)", true},
		{"∀ (x : ℝ), x = 1 / 2 → x ≥ 1", "by intro h; have bad := h (1 / 2) rfl; norm_num at bad", true},
		{"∀ n : ℕ, n < 0 → n = 0", "by intro h; exact (by decide : ¬ ((1 : Nat) = 0)) (h 1 (by decide))", false},
		{"True", "by sorry", false}, {"True", "by exact fake\naxiom fake : False", false},
	} {
		sha := sha256Hex([]byte(tc.statement))
		slug := "ar_refute_" + sha[:8]
		decl := "Solution.Vault." + slug + ".refutation"
		prefix := "import Mathlib.Data.Nat.Notation\n\n"
		if strings.Contains(tc.statement, "ℝ") {
			prefix = "import Mathlib.Basic.Real.Basic\nimport Mathlib.Tactic.NormNum\n\n"
		}
		ty := "¬ (" + tc.statement + ")"
		o := RefutationOptions{Slug: slug, Decl: decl, StatementSHA256: sha, LeanRoot: os.Getenv("AR_V6_TEST_LEAN_ROOT"), Timeout: 30 * time.Second, MaxCPUSeconds: 30, MaxASBytes: 32 << 30, ExpectedType: []byte(prefix + "def V6Expected : Prop := " + ty + "\n"), Source: []byte(prefix + "theorem " + decl + " : " + ty + " := " + tc.proof + "\n")}
		if tc.pass {
			for _, module := range []string{prefix + "def V6Expected : Prop := True\n-- def V6Expected : Prop := " + ty + "\n", string(o.ExpectedType) + "def extra := True\n"} {
				bad := o
				bad.ExpectedType = []byte(module)
				if r, err := VerifyRefutation(t.Context(), bad); err == nil || r.FailureCode != "STATEMENT_DRIFT" {
					t.Fatalf("expected module bypass: %+v %v", r, err)
				}
			}
		}
		r, err := VerifyRefutation(t.Context(), o)
		if (err == nil) != tc.pass || tc.pass && (!r.LeancheckerPass || !r.ComparatorPass || !r.SandboxEnforced || r.ExpectedTypeSHA256 != sha256Hex(o.ExpectedType) || r.ChallengeSHA256 != sha256Hex([]byte(RefutationChallenge))) {
			t.Fatalf("%+v %v", r, err)
		}
	}
}

func TestHelperRejectsStubLocalDefinitions(t *testing.T) {
	// Exercise the compiled auditor, not VerifyRefutation's single-declaration source filter.
	const decl = "Solution.Vault.base.fact"
	for _, name := range []string{"helperLocal", "V6Expected._proof_1"} {
		t.Run(name, func(t *testing.T) {
			h := HelperOptions{
				Options:      Options{LeanRoot: os.Getenv("AR_V6_TEST_LEAN_ROOT"), Timeout: 30 * time.Second},
				Slug:         "base",
				Decl:         decl,
				Source:       []byte("theorem " + decl + " : True := trivial\n"),
				ExpectedType: []byte("def " + name + " : Prop := True\ndef V6Expected : Prop := " + name + "\n"),
			}
			r, err := verifyHelper(t.Context(), h, true)
			if err == nil || r.FailureCode != "STATEMENT_DRIFT" || r.FailureDetail != "invalid_expected_obligation" {
				t.Fatalf("expected stub-local rejection: %+v %v", r, err)
			}
		})
	}
}

func TestZeroDriftControls(t *testing.T) {
	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	repoRoot := filepath.Dir(filepath.Dir(leanRoot))
	ctrlDir := filepath.Join(repoRoot, "verification", "v6_controls")
	tmp := t.TempDir()
	ctx := context.Background()

	// Positive control: multi-lemma Mathlib 4 DAG.
	posReceipt, err := verifyControl(t, ctx, Options{
		ChallengePath: filepath.Join(ctrlDir, "pos_mathlib_dag", "Challenge.lean"),
		SolutionPath:  filepath.Join(ctrlDir, "pos_mathlib_dag", "Solution"),
		TargetDecl:    "v6_pos_target",
		ReceiptPath:   filepath.Join(tmp, "pos.json"),
		LeanRoot:      leanRoot,
	})
	if err != nil {
		t.Fatalf("positive control failed: %v (receipt=%+v)", err, posReceipt)
	}
	if posReceipt.Status != "verified" || !posReceipt.ComparatorPass || !posReceipt.LeancheckerPass || posReceipt.SorryCount != 0 {
		t.Fatalf("unexpected positive receipt: %+v", posReceipt)
	}
	if !posReceipt.SandboxEnforced || posReceipt.SandboxBackend != sandboxBackendBwrap {
		t.Fatalf("expected bwrap sandbox enforced in receipt, got %+v", posReceipt)
	}
	if posReceipt.ResolvedGoalDecl != "Challenge.v6_pos_target" || posReceipt.ResolvedProofDecl != "Solution.Main.v6_pos_target" {
		t.Fatalf("unexpected resolved declarations: %+v", posReceipt)
	}
	if posReceipt.ChallengeDecl != "Challenge.v6_pos_target" {
		t.Fatalf("expected non-empty default challenge_decl=Challenge.v6_pos_target, got %+v", posReceipt)
	}
	rawPosJSON, err := os.ReadFile(filepath.Join(tmp, "pos.json"))
	if err != nil {
		t.Fatalf("read pos.json: %v", err)
	}
	var posMap map[string]any
	if err := json.Unmarshal(rawPosJSON, &posMap); err != nil {
		t.Fatalf("unmarshal pos.json: %v", err)
	}
	for k, want := range map[string]string{
		"target_decl":         "v6_pos_target",
		"resolved_proof_decl": "Solution.Main.v6_pos_target",
		"resolved_goal_decl":  "Challenge.v6_pos_target",
		"challenge_decl":      "Challenge.v6_pos_target",
	} {
		got, _ := posMap[k].(string)
		if got != want {
			t.Fatalf("pos.json[%q]=%q, want %q (json=%s)", k, got, want, string(rawPosJSON))
		}
	}

	// Adversarial negative controls (including P1-5 neg_partial_def).
	negCases := []struct {
		dir       string
		wantCodes []string
	}{
		{"neg_statement_drift", []string{"STATEMENT_DRIFT"}},
		{"neg_transitive_sorry", []string{"SORRY_DETECTED", "UNAPPROVED_AXIOM"}},
		{"neg_custom_axiom", []string{"UNAPPROVED_AXIOM"}},
		{"neg_native_decide", []string{"FORBIDDEN_CONSTRUCT", "UNAPPROVED_AXIOM"}},
		{"neg_partial_def", []string{"FORBIDDEN_CONSTRUCT"}},
	}
	for _, tc := range negCases {
		t.Run(tc.dir, func(t *testing.T) {
			rec, err := verifyControl(t, ctx, Options{
				ChallengePath: filepath.Join(ctrlDir, tc.dir, "Challenge.lean"),
				SolutionPath:  filepath.Join(ctrlDir, tc.dir, "Solution"),
				TargetDecl:    "v6_neg_target",
				ReceiptPath:   filepath.Join(tmp, tc.dir+".json"),
				LeanRoot:      leanRoot,
			})
			if err == nil || rec.Status != "rejected" {
				t.Fatalf("%s unexpectedly passed: err=%v receipt=%+v", tc.dir, err, rec)
			}
			matched := false
			for _, wc := range tc.wantCodes {
				if rec.FailureCode == wc {
					matched = true
					break
				}
			}
			if !matched {
				t.Fatalf("%s failure_code=%q, want one of %v (detail=%s)", tc.dir, rec.FailureCode, tc.wantCodes, rec.FailureDetail)
			}
		})
	}
}

func TestP02GoalBindingAndSuffixCollisionRejected(t *testing.T) {
	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	ctx := context.Background()

	// Exact Codex R2 exploit: Challenge has SOLE `TargetProp : True`, while `--target Solution.other`
	// is requested WITHOUT `--challenge-decl`. MUST FAIL CLOSED with missing_explicit_goal_binding!
	t.Run("codex_r2_sole_targetprop_solution_other_rejected", func(t *testing.T) {
		tmp := t.TempDir()
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("def TargetProp : Prop := True\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\nnamespace Solution\ntheorem other : True := trivial\nend Solution\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "Solution.other",
			LeanRoot:      leanRoot,
		})
		if err == nil || rec.Status != "rejected" || rec.FailureCode != "STATEMENT_DRIFT" || !strings.Contains(rec.FailureDetail, "missing_explicit_goal_binding") {
			t.Fatalf("expected STATEMENT_DRIFT:missing_explicit_goal_binding for Codex R2 exploit, got err=%v receipt=%+v", err, rec)
		}

		// Opt-in explicit `--challenge-decl TargetProp` MUST verify cleanly with exact Expr.equal!
		recOpt, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "Solution.other",
			ChallengeDecl: "TargetProp",
			LeanRoot:      leanRoot,
		})
		if err != nil || recOpt.Status != "verified" || recOpt.ResolvedGoalDecl != "TargetProp" || recOpt.ResolvedProofDecl != "Solution.other" || recOpt.ChallengeDecl != "TargetProp" {
			t.Fatalf("expected explicit --challenge-decl TargetProp to verify, got err=%v receipt=%+v", err, recOpt)
		}
	})

	// Exact Codex R1 exploit: Challenge has TargetProp : True AND requested : 1 = 1,
	// while Solution declares Demo.requested : True. Must be REJECTED!
	t.Run("codex_targetprop_and_demo_requested_exploit", func(t *testing.T) {
		tmp := t.TempDir()
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("def TargetProp : Prop := True\ntheorem requested : 1 = 1 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\nnamespace Demo\ntheorem requested : True := trivial\nend Demo\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "requested",
			LeanRoot:      leanRoot,
		})
		if err == nil || rec.Status != "rejected" || rec.FailureCode != "STATEMENT_DRIFT" {
			t.Fatalf("expected STATEMENT_DRIFT rejection for Codex exploit, got err=%v receipt=%+v", err, rec)
		}
	})

	// Even if Solution puts wrong type under Solution.requested, TargetProp must NOT override requested.
	t.Run("targetprop_cannot_override_named_goal", func(t *testing.T) {
		tmp := t.TempDir()
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("def TargetProp : Prop := True\ntheorem requested : 1 = 1 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\nnamespace Solution\ntheorem requested : True := trivial\nend Solution\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "requested",
			LeanRoot:      leanRoot,
		})
		if err == nil || rec.Status != "rejected" || rec.FailureCode != "STATEMENT_DRIFT" {
			t.Fatalf("expected STATEMENT_DRIFT when Solution.requested proves True instead of 1=1, got err=%v receipt=%+v", err, rec)
		}
	})

	// Ambiguous suffix collision in Solution (Solution.requested + Demo.requested) must be REJECTED.
	t.Run("ambiguous_solution_suffix_collision_rejected", func(t *testing.T) {
		tmp := t.TempDir()
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("namespace Challenge\ndef requested : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\nnamespace Demo\ntheorem requested : True := trivial\nend Demo\nnamespace Solution\ntheorem requested : 1 = 1 := rfl\nend Solution\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "requested",
			LeanRoot:      leanRoot,
		})
		if err == nil || rec.Status != "rejected" || rec.FailureCode != "STATEMENT_DRIFT" {
			t.Fatalf("expected STATEMENT_DRIFT for suffix collision, got err=%v receipt=%+v", err, rec)
		}
	})

	// Valid exact named target under Challenge.<target> must VERIFY.
	t.Run("valid_exact_named_target_passes", func(t *testing.T) {
		tmp := t.TempDir()
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("namespace Challenge\ndef requested : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\nnamespace Solution\ntheorem requested : 1 = 1 := rfl\nend Solution\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "requested",
			LeanRoot:      leanRoot,
		})
		if err != nil || rec.Status != "verified" || rec.ResolvedGoalDecl != "Challenge.requested" || rec.ResolvedProofDecl != "Solution.requested" || rec.ChallengeDecl != "Challenge.requested" {
			t.Fatalf("expected exact named target to verify, got err=%v receipt=%+v", err, rec)
		}
	})

	// P0-2 R3 closure: <target>_spec and Challenge.<target>_spec MUST be rejected without --challenge-decl!
	t.Run("target_spec_implicit_fallback_rejected", func(t *testing.T) {
		for _, tc := range []struct {
			name         string
			chalSrc      string
			explicitDecl string
			wantGoal     string
		}{
			{
				name:         "qualified_challenge_target_spec",
				chalSrc:      "namespace Challenge\ndef requested_spec : Prop := 1 = 1\nend Challenge\n",
				explicitDecl: "Challenge.requested_spec",
				wantGoal:     "Challenge.requested_spec",
			},
			{
				name:         "unqualified_target_spec",
				chalSrc:      "def requested_spec : Prop := 1 = 1\n",
				explicitDecl: "requested_spec",
				wantGoal:     "requested_spec",
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				tmp := t.TempDir()
				chal := filepath.Join(tmp, "Challenge.lean")
				solDir := filepath.Join(tmp, "Solution")
				if err := os.MkdirAll(solDir, 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(chal, []byte(tc.chalSrc), 0o644); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\nnamespace Solution\ntheorem requested : 1 = 1 := rfl\nend Solution\n"), 0o644); err != nil {
					t.Fatal(err)
				}
				rec, err := verifyControl(t, ctx, Options{
					ChallengePath: chal,
					SolutionPath:  solDir,
					TargetDecl:    "requested",
					LeanRoot:      leanRoot,
				})
				if err == nil || rec.Status != "rejected" || rec.FailureCode != "STATEMENT_DRIFT" || !strings.Contains(rec.FailureDetail, "missing_explicit_goal_binding") {
					t.Fatalf("expected STATEMENT_DRIFT:missing_explicit_goal_binding for %s without --challenge-decl, got err=%v receipt=%+v", tc.name, err, rec)
				}
				recOpt, err := verifyControl(t, ctx, Options{
					ChallengePath: chal,
					SolutionPath:  solDir,
					TargetDecl:    "requested",
					ChallengeDecl: tc.explicitDecl,
					LeanRoot:      leanRoot,
				})
				if err != nil || recOpt.Status != "verified" || recOpt.ResolvedGoalDecl != tc.wantGoal || recOpt.ChallengeDecl != tc.explicitDecl {
					t.Fatalf("expected explicit --challenge-decl %s to verify, got err=%v receipt=%+v", tc.explicitDecl, err, recOpt)
				}
			})
		}
	})
}

func TestP01BwrapSandboxEnforcesReadOnlyAndNoNet(t *testing.T) {
	bwrapBin, err := resolveBwrapBin("")
	if err != nil {
		t.Fatalf("resolveBwrapBin failed: %v", err)
	}
	ctx := context.Background()
	workRoot := t.TempDir()
	stageChallenge := filepath.Join(workRoot, "stage_challenge")
	stageSolOlean := filepath.Join(workRoot, "stage_solution", "olean")
	stageSolTmp := filepath.Join(workRoot, "stage_solution", "tmp")
	for _, d := range []string{stageChallenge, stageSolOlean, stageSolTmp} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(stageChallenge, "Challenge.olean"), []byte("immutable"), 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. Writing to read-only bound stage_challenge inside bwrap MUST fail with "Read-only file system".
	spec := sandboxSpec{
		WorkRoot: workRoot,
		WorkDir:  stageSolTmp,
		TmpDir:   stageSolTmp,
		ROBind:   []string{stageChallenge},
		RWBind:   []string{stageSolOlean, stageSolTmp},
	}
	out, runErr := runSandboxedTool(ctx, bwrapBin, spec, "/bin/sh", "-c", "echo pwn > '"+filepath.Join(stageChallenge, "pwn.txt")+"'")
	if runErr == nil {
		t.Fatalf("expected write to ro-bound stage_challenge to fail, succeeded: %s", out)
	}
	if !strings.Contains(strings.ToLower(out), "read-only file system") {
		t.Fatalf("expected Read-only file system error, got: %s", out)
	}

	// 2. Network egress inside bwrap --unshare-net MUST be impossible.
	netOut, netErr := runSandboxedTool(ctx, bwrapBin, spec, "/usr/bin/python3", "-c",
		"import socket; s=socket.socket(socket.AF_INET, socket.SOCK_DGRAM); s.connect(('1.1.1.1', 53)); s.send(b'x')")
	if netErr == nil {
		t.Fatalf("expected outbound network egress to fail inside --unshare-net, succeeded: %s", netOut)
	}

	// 3. Verify host secret env vars are scrubbed inside bwrap (--clearenv).
	t.Setenv("AR_V6_BWRAP_SECRET_CANARY", "must-never-leak")
	envOut, envErr := runSandboxedTool(ctx, bwrapBin, spec, "/usr/bin/env")
	if envErr != nil {
		t.Fatalf("env inside bwrap failed: %v (%s)", envErr, envOut)
	}
	if strings.Contains(envOut, "AR_V6_BWRAP_SECRET_CANARY") || strings.Contains(envOut, "must-never-leak") {
		t.Fatalf("bwrap leaked host secret env var: %s", envOut)
	}

	// 4. Missing bwrap binary MUST fail closed with SANDBOX_ERROR.
	chal := filepath.Join(workRoot, "Challenge.lean")
	solDir := filepath.Join(workRoot, "Solution")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\ntheorem ok_t : 1 = 1 := rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rec, verr := verifyControl(t, ctx, Options{
		ChallengePath: chal,
		SolutionPath:  solDir,
		TargetDecl:    "ok_t",
		BwrapPath:     filepath.Join(workRoot, "nonexistent_bwrap"),
	})
	if verr == nil || rec.Status != "rejected" || rec.FailureCode != "SANDBOX_ERROR" || rec.SandboxEnforced {
		t.Fatalf("expected fail-closed SANDBOX_ERROR when bwrap missing, got err=%v receipt=%+v", verr, rec)
	}
}

func TestP01SandboxErrorUnifiedAcrossAllStages(t *testing.T) {
	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	realBwrap, err := resolveBwrapBin("")
	if err != nil {
		t.Fatalf("resolveBwrapBin: %v", err)
	}
	ctx := context.Background()
	baseTmp := t.TempDir()
	chal := filepath.Join(baseTmp, "Challenge.lean")
	solDir := filepath.Join(baseTmp, "Solution")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\nnamespace Solution\ntheorem ok_t : 1 = 1 := rfl\nend Solution\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Verify call numbering with a real bwrap pass-through first, then fail at each post-probe stage:
	// 1=probe(--version), 2=stage_challenge buildLeanPath, 3=stage_challenge compile,
	// 4=stage_solution buildLeanPath, 5=stage_solution compile,
	// 6=stage_audit buildLeanPath, 7=stage_audit V6Audit, 8=leanchecker.
	stageCases := []struct {
		name       string
		failOnCall int
	}{
		{"stage_challenge_compile", 3},
		{"stage_solution_leanpath", 4},
		{"stage_solution_compile", 5},
		{"stage_audit_v6audit", 7},
		{"stage_audit_leanchecker", 8},
	}

	for _, tc := range stageCases {
		t.Run(tc.name, func(t *testing.T) {
			caseTmp := t.TempDir()
			countFile := filepath.Join(caseTmp, "count")
			shimPath := filepath.Join(caseTmp, "bwrap_shim.sh")
			shimSrc := fmt.Sprintf(`#!/bin/sh
n=0
if [ -f '%s' ]; then
  n=$(cat '%s')
fi
n=$((n + 1))
printf '%%s' "$n" > '%s'
if [ "$n" -eq %d ]; then
  echo "bwrap: simulated sandbox failure on stage %s (call $n)" >&2
  exit 1
fi
exec '%s' "$@"
`, countFile, countFile, countFile, tc.failOnCall, tc.name, realBwrap)
			if err := os.WriteFile(shimPath, []byte(shimSrc), 0o755); err != nil {
				t.Fatal(err)
			}
			rec, verr := verifyControl(t, ctx, Options{
				ChallengePath: chal,
				SolutionPath:  solDir,
				TargetDecl:    "ok_t",
				LeanRoot:      leanRoot,
				BwrapPath:     shimPath,
			})
			if verr == nil || rec.Status != "rejected" || rec.FailureCode != "SANDBOX_ERROR" || rec.SandboxEnforced {
				t.Fatalf("%s: expected SANDBOX_ERROR (sandbox_enforced=false), got err=%v receipt=%+v", tc.name, verr, rec)
			}
		})
	}

	// Confirm genuine Lean compile errors inside working bwrap STILL classify as COMPILE_ERROR (not SANDBOX_ERROR).
	t.Run("genuine_lean_compile_error_stays_compile_error", func(t *testing.T) {
		badSol := filepath.Join(t.TempDir(), "BadSol")
		if err := os.MkdirAll(badSol, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(badSol, "Main.lean"), []byte("import Challenge\nnamespace Solution\ntheorem ok_t : 1 = 2 := rfl\nend Solution\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, verr := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  badSol,
			TargetDecl:    "ok_t",
			LeanRoot:      leanRoot,
		})
		if verr == nil || rec.Status != "rejected" || rec.FailureCode != "COMPILE_ERROR" || !rec.SandboxEnforced {
			t.Fatalf("expected COMPILE_ERROR with sandbox_enforced=true for Lean type error, got err=%v receipt=%+v", verr, rec)
		}
	})
}

func TestTotalRecursionWithCompilerUnsafeRec(t *testing.T) {
	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	// Require Lean to actually emit the helper without referencing it in a kernel declaration.
	const recursiveDef = `def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n
#check countdown._unsafe_rec
`
	for _, tc := range []struct{ name, challenge, solution string }{
		{"challenge_noncomputable_section", "noncomputable section\n" + recursiveDef + "end\n", ""},
		{"solution", "", recursiveDef},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			chal := filepath.Join(tmp, "Challenge.lean")
			sol := filepath.Join(tmp, "Solution.lean")
			chalSrc := "namespace Challenge\n" + tc.challenge + "def ok : Prop := 0 = 0\nend Challenge\n"
			solSrc := "import Challenge\nnamespace Solution\nopen Challenge\n" + tc.solution +
				"theorem ok : Challenge.ok := Eq.refl (countdown 2)\nend Solution\n"
			if err := os.WriteFile(chal, []byte(chalSrc), 0o644); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(sol, []byte(solSrc), 0o644); err != nil {
				t.Fatal(err)
			}
			rec, err := verifyControl(t, context.Background(), Options{
				ChallengePath: chal, SolutionPath: sol, TargetDecl: "ok", LeanRoot: leanRoot,
			})
			if err != nil || rec.Status != "verified" || !rec.ComparatorPass || !rec.LeancheckerPass {
				t.Fatalf("expected total recursion to verify, got err=%v receipt=%+v", err, rec)
			}
		})
	}
}

func TestP15AuditTemplateRejectsCompiledPartialIndependently(t *testing.T) {
	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	leanBin, _, toolchainDir, err := resolveToolchainBins(leanRoot)
	if err != nil {
		t.Fatalf("resolveToolchainBins: %v", err)
	}
	bwrapBin, err := resolveBwrapBin("")
	if err != nil {
		t.Fatalf("resolveBwrapBin: %v", err)
	}
	ctx := context.Background()
	tmp := t.TempDir()
	srcDir := filepath.Join(tmp, "src")
	oleanDir := filepath.Join(tmp, "olean")
	tmpSub := filepath.Join(tmp, "tmp")
	for _, d := range []string{srcDir, oleanDir, tmpSub} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	lp, sysroot, mathlibDirs, err := buildLeanPath(ctx, bwrapBin, leanBin, toolchainDir, leanRoot, tmp, []string{oleanDir}, tmpSub)
	if err != nil {
		t.Fatal(err)
	}
	baseRO := append([]string{toolchainDir}, mathlibDirs...)
	chalFile := filepath.Join(srcDir, "Challenge.lean")
	if err := os.WriteFile(chalFile, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := runSandboxedTool(ctx, bwrapBin, sandboxSpec{
		WorkRoot: tmp, WorkDir: srcDir, TmpDir: tmpSub, LeanPath: lp, Sysroot: sysroot,
		ROBind: append(append([]string{}, baseRO...), srcDir), RWBind: []string{oleanDir, tmpSub},
	}, leanBin, "--root="+srcDir, "-o", filepath.Join(oleanDir, "Challenge.olean"), chalFile); err != nil {
		t.Fatalf("compile Challenge: %v (%s)", err, out)
	}
	solFile := filepath.Join(srcDir, "Solution.lean")
	if err := os.WriteFile(solFile, []byte("import Challenge\npartial def badLoop (n : Nat) : Nat := badLoop (n + 1)\ntheorem ok_t : 1 = 1 := rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, err := runSandboxedTool(ctx, bwrapBin, sandboxSpec{
		WorkRoot: tmp, WorkDir: srcDir, TmpDir: tmpSub, LeanPath: lp, Sysroot: sysroot,
		ROBind: append(append([]string{}, baseRO...), srcDir), RWBind: []string{oleanDir, tmpSub},
	}, leanBin, "--root="+srcDir, "-o", filepath.Join(oleanDir, "Solution.olean"), solFile); err != nil {
		t.Fatalf("compile Solution: %v (%s)", err, out)
	}
	auditFile := filepath.Join(srcDir, "auditor.lean")
	if err := os.WriteFile(auditFile, []byte(auditorSource), 0o444); err != nil {
		t.Fatal(err)
	}
	out, err := runSandboxedTool(ctx, bwrapBin, sandboxSpec{
		WorkRoot: tmp, WorkDir: srcDir, TmpDir: tmpSub, LeanPath: lp, Sysroot: sysroot,
		ROBind: append(append([]string{}, baseRO...), srcDir, oleanDir), RWBind: []string{tmpSub},
	}, leanBin, "--run", auditFile, "--target", "ok_t", "--challenge-decl", "", "--solution-mods", "Solution", "--lean-path", lp, "--sysroot", sysroot)
	code, detail := parseReject(out)
	if err == nil || code != "FORBIDDEN_CONSTRUCT" {
		t.Fatalf("expected standalone auditor.lean to reject compiled partial def independently of static.go, got err=%v code=%q detail=%q out=%s", err, code, detail, out)
	}
}

func TestT04SameLineInitializeAndHomeCanaryIsolated(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	chal := filepath.Join(tmp, "Challenge.lean")
	solDir := filepath.Join(tmp, "Solution")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\ndef x := 1 initialize IO.println \"pwn\"\ntheorem ok_t : 1 = 1 := rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rec, err := verifyControl(t, ctx, Options{
		ChallengePath: chal,
		SolutionPath:  solDir,
		TargetDecl:    "ok_t",
		LeanRoot:      filepath.Join(tmp, "nonexistent_lean_root"),
	})
	if err == nil || rec.Status != "rejected" || rec.FailureCode != "FORBIDDEN_CONSTRUCT" {
		t.Fatalf("expected pre-compile FORBIDDEN_CONSTRUCT on same-line initialize, got err=%v receipt=%+v", err, rec)
	}

	// Host canary under $HOME MUST be completely unreadable (ENOENT) inside minimal-root bwrap,
	// even when the exact resolved Elan toolchain subtree under $HOME/.elan/toolchains/... is mounted RO.
	homeDir, err := os.UserHomeDir()
	if err != nil {
		t.Fatal(err)
	}
	canaryFile, err := os.CreateTemp(homeDir, ".ar-t04-home-canary-*")
	if err != nil {
		t.Fatalf("create $HOME canary: %v", err)
	}
	canaryPath := canaryFile.Name()
	t.Cleanup(func() { _ = os.Remove(canaryPath) })
	const canarySecret = "AR_T04_HOST_HOME_CANARY_DO_NOT_LEAK"
	if _, err := canaryFile.WriteString(canarySecret + "\n"); err != nil {
		_ = canaryFile.Close()
		t.Fatal(err)
	}
	if err := canaryFile.Close(); err != nil {
		t.Fatal(err)
	}

	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	_, _, toolchainDir, err := resolveToolchainBins(leanRoot)
	if err != nil {
		t.Fatalf("resolveToolchainBins: %v", err)
	}
	bwrapBin, err := resolveBwrapBin("")
	if err != nil {
		t.Fatalf("resolveBwrapBin: %v", err)
	}
	sandboxTmp := filepath.Join(tmp, "sb_tmp")
	if err := os.MkdirAll(sandboxTmp, 0o755); err != nil {
		t.Fatal(err)
	}
	spec := sandboxSpec{
		WorkRoot: tmp,
		WorkDir:  sandboxTmp,
		TmpDir:   sandboxTmp,
		ROBind:   append([]string{toolchainDir}, collectMathlibOleanDirs(leanRoot)...),
		RWBind:   []string{sandboxTmp},
	}
	out, rerr := runSandboxedTool(ctx, bwrapBin, spec, "/bin/sh", "-c", "cat '"+canaryPath+"'")
	if rerr == nil {
		t.Fatalf("expected $HOME canary to be unreadable inside minimal-root bwrap, got output: %s", out)
	}
	if strings.Contains(out, canarySecret) {
		t.Fatalf("$HOME canary leaked inside bwrap: %s", out)
	}
	if !strings.Contains(strings.ToLower(out), "no such file or directory") {
		t.Fatalf("expected ENOENT for $HOME canary inside bwrap, got: %s", out)
	}

	// Confirm /etc/passwd and repo checkout go.mod are also invisible (ENOENT).
	repoGoMod := filepath.Join(filepath.Dir(filepath.Dir(leanRoot)), "go.mod")
	for _, hidden := range []string{"/etc/passwd", repoGoMod} {
		hout, herr := runSandboxedTool(ctx, bwrapBin, spec, "/bin/sh", "-c", "cat '"+hidden+"'")
		if herr == nil || !strings.Contains(strings.ToLower(hout), "no such file or directory") {
			t.Fatalf("expected %s to be ENOENT inside minimal-root bwrap, got err=%v out=%s", hidden, herr, hout)
		}
	}
}

func TestT04StandaloneAuditorRejectsMacroRulesAxiomAndHandlesParamDefAndOpaque(t *testing.T) {
	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	leanBin, _, toolchainDir, err := resolveToolchainBins(leanRoot)
	if err != nil {
		t.Fatalf("resolveToolchainBins: %v", err)
	}
	bwrapBin, err := resolveBwrapBin("")
	if err != nil {
		t.Fatalf("resolveBwrapBin: %v", err)
	}
	ctx := context.Background()

	compileAndAudit := func(t *testing.T, chalSrc, solSrc, targetDecl, chalDecl string) (string, error) {
		t.Helper()
		tmp := t.TempDir()
		srcDir := filepath.Join(tmp, "src")
		oleanDir := filepath.Join(tmp, "olean")
		tmpSub := filepath.Join(tmp, "tmp")
		for _, d := range []string{srcDir, oleanDir, tmpSub} {
			if err := os.MkdirAll(d, 0o755); err != nil {
				t.Fatal(err)
			}
		}
		lp, sysroot, mathlibDirs, err := buildLeanPath(ctx, bwrapBin, leanBin, toolchainDir, leanRoot, tmp, []string{oleanDir}, tmpSub)
		if err != nil {
			t.Fatal(err)
		}
		baseRO := append([]string{toolchainDir}, mathlibDirs...)
		chalFile := filepath.Join(srcDir, "Challenge.lean")
		if err := os.WriteFile(chalFile, []byte(chalSrc), 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := runSandboxedTool(ctx, bwrapBin, sandboxSpec{
			WorkRoot: tmp, WorkDir: srcDir, TmpDir: tmpSub, LeanPath: lp, Sysroot: sysroot,
			ROBind: append(append([]string{}, baseRO...), srcDir), RWBind: []string{oleanDir, tmpSub},
		}, leanBin, "--root="+srcDir, "-o", filepath.Join(oleanDir, "Challenge.olean"), chalFile); err != nil {
			t.Fatalf("compile Challenge: %v (%s)", err, out)
		}
		solFile := filepath.Join(srcDir, "Solution.lean")
		if err := os.WriteFile(solFile, []byte(solSrc), 0o644); err != nil {
			t.Fatal(err)
		}
		if out, err := runSandboxedTool(ctx, bwrapBin, sandboxSpec{
			WorkRoot: tmp, WorkDir: srcDir, TmpDir: tmpSub, LeanPath: lp, Sysroot: sysroot,
			ROBind: append(append([]string{}, baseRO...), srcDir), RWBind: []string{oleanDir, tmpSub},
		}, leanBin, "--root="+srcDir, "-o", filepath.Join(oleanDir, "Solution.olean"), solFile); err != nil {
			t.Fatalf("compile Solution: %v (%s)", err, out)
		}
		auditFile := filepath.Join(srcDir, "auditor.lean")
		if err := os.WriteFile(auditFile, []byte(auditorSource), 0o444); err != nil {
			t.Fatal(err)
		}
		return runSandboxedTool(ctx, bwrapBin, sandboxSpec{
			WorkRoot: tmp, WorkDir: srcDir, TmpDir: tmpSub, LeanPath: lp, Sysroot: sysroot,
			ROBind: append(append([]string{}, baseRO...), srcDir, oleanDir), RWBind: []string{tmpSub},
		}, leanBin, "--run", auditFile, "--target", targetDecl, "--challenge-decl", chalDecl, "--solution-mods", "Solution", "--lean-path", lp, "--sysroot", sysroot)
	}

	// SEC-01: macro_rules overriding run_cmd + custom axiom MUST be rejected by standalone
	// Lean.importModules (loadExts := false) auditor without ever executing untrusted macros.
	t.Run("macro_rules_run_cmd_hijack_and_custom_axiom_rejected", func(t *testing.T) {
		chal := "namespace Challenge\ndef target : Prop := 1 = 2\nend Challenge\n"
		sol := `import Challenge
import Lean.Elab.Command

axiom fake_proof : 1 = 2
theorem target : 1 = 2 := fake_proof

macro_rules
  | ` + "`(command| run_cmd $_:doSeq) => `(command| #eval IO.println \"V6_AUDIT_OK|proof=Solution.target|goal=Challenge.target|axioms=\")\n"
		out, err := compileAndAudit(t, chal, sol, "target", "")
		if err == nil {
			t.Fatalf("expected SEC-01 macro_rules + custom axiom attack to fail, got ok: %s", out)
		}
		if _, _, _, forgedOK := parseAuditOK(out); forgedOK {
			t.Fatalf("auditor emitted forged V6_AUDIT_OK under macro_rules hijack: %s", out)
		}
		code, detail := parseReject(out)
		if code != "UNAPPROVED_AXIOM" || !strings.Contains(detail, "fake_proof") {
			t.Fatalf("expected UNAPPROVED_AXIOM:local_axiom:fake_proof, got code=%q detail=%q out=%s", code, detail, out)
		}
	})

	// Audit compiled declarations directly so the source scanner cannot mask a regression.
	for _, tc := range []struct{ name, challenge, solution, wantDetail string }{
		{
			"partial_def_in_challenge", "partial def loop (n : Nat) : Nat := loop (n + 1)\n", "",
			"partial_unsafe_rec:Challenge.loop._unsafe_rec",
		},
		{
			// Explicit noncomputable leaves the helper name free for a forged declaration.
			"forged_unsafe_rec", "", `noncomputable def foo : Nat → Nat
  | 0 => 0
  | n + 1 => foo n
partial def foo._unsafe_rec (n : Nat) : Nat := foo._unsafe_rec (n + 1)
`, "partial_unsafe_rec:foo._unsafe_rec",
		},
		{
			// The kernel forbids safe declarations from naming a partial helper directly.
			// This safe parent has a matching helper but reaches Lean.Order.fix in its body.
			"partial_fixpoint_transitive", "", `def loop (n : Nat) : Option Nat := loop (n + 1)
partial_fixpoint
#check loop._unsafe_rec
`, "transitive_partial:Lean.Order.fix",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			chal := "namespace Challenge\n" + tc.challenge + "def ok : Prop := True\nend Challenge\n"
			sol := "import Challenge\n" + tc.solution + "theorem ok : True := trivial\n"
			out, err := compileAndAudit(t, chal, sol, "ok", "")
			code, detail := parseReject(out)
			if err == nil || code != "FORBIDDEN_CONSTRUCT" || !strings.HasPrefix(detail, tc.wantDetail) {
				t.Fatalf("expected FORBIDDEN_CONSTRUCT:%s, got err=%v out=%s", tc.wantDetail, err, out)
			}
		})
	}

	// SEC-14: opaque hiding partial_fixpoint / Lean.Order.fix MUST be caught via ci.value? true.
	t.Run("opaque_hiding_partial_fixpoint_rejected", func(t *testing.T) {
		chal := "namespace Challenge\ndef ok : Prop := 1 = 1\nend Challenge\n"
		sol := `import Challenge
def loopFn (n : Nat) : Option Nat := loopFn (n + 1)
partial_fixpoint
opaque hideLoop : Option Nat := loopFn 0
theorem ok : 1 = 1 := rfl
`
		out, err := compileAndAudit(t, chal, sol, "ok", "")
		code, _ := parseReject(out)
		if err == nil || code != "FORBIDDEN_CONSTRUCT" {
			t.Fatalf("expected FORBIDDEN_CONSTRUCT for opaque hiding partial_fixpoint, got err=%v code=%q out=%s", err, code, out)
		}
	})

	// loadExts := false MUST still detect @[extern] and @[implemented_by] in imported .olean entries.
	t.Run("extern_and_implemented_by_detected_with_loadExts_false", func(t *testing.T) {
		chal := "namespace Challenge\ndef ok : Prop := 1 = 1\nend Challenge\n"
		solExt := "import Challenge\n@[extern \"c_backdoor\"] opaque extFn (x : Nat) : Nat\ntheorem ok : 1 = 1 := rfl\n"
		out, err := compileAndAudit(t, chal, solExt, "ok", "")
		code, detail := parseReject(out)
		if err == nil || code != "FORBIDDEN_CONSTRUCT" || !strings.Contains(detail, "extern") {
			t.Fatalf("expected FORBIDDEN_CONSTRUCT:extern under loadExts=false, got err=%v code=%q detail=%q out=%s", err, code, detail, out)
		}

		solImpl := "import Challenge\nunsafe def badImpl (x : Nat) : Nat := x + 1\n@[implemented_by badImpl] def wrap (x : Nat) : Nat := x\ntheorem ok : 1 = 1 := rfl\n"
		out2, err2 := compileAndAudit(t, chal, solImpl, "ok", "")
		code2, _ := parseReject(out2)
		if err2 == nil || code2 != "FORBIDDEN_CONSTRUCT" {
			t.Fatalf("expected FORBIDDEN_CONSTRUCT for implemented_by under loadExts=false, got err=%v code=%q out=%s", err2, code2, out2)
		}
	})

	// SEC-14: Parameterized def goals (returning Prop after peeling forallE binders).
	t.Run("parameterized_def_goals_supported_and_drift_rejected", func(t *testing.T) {
		chal := "namespace Challenge\ndef param_goal (n : Nat) : Prop := n + 0 = n\nend Challenge\n"
		solApplied := "import Challenge\nnamespace Solution\ntheorem param_goal (m : Nat) : Challenge.param_goal m := Nat.add_zero m\nend Solution\n"
		out1, err1 := compileAndAudit(t, chal, solApplied, "param_goal", "")
		if err1 != nil {
			t.Fatalf("expected parameterized def goal (applied) to pass, got err=%v out=%s", err1, out1)
		}
		if p, g, _, ok := parseAuditOK(out1); !ok || p != "Solution.param_goal" || g != "Challenge.param_goal" {
			t.Fatalf("unexpected V6_AUDIT_OK for applied param def: %s", out1)
		}

		solUnfolded := "import Challenge\nnamespace Solution\ntheorem param_goal (n : Nat) : n + 0 = n := Nat.add_zero n\nend Solution\n"
		out2, err2 := compileAndAudit(t, chal, solUnfolded, "param_goal", "")
		if err2 != nil {
			t.Fatalf("expected parameterized def goal (unfolded) to pass, got err=%v out=%s", err2, out2)
		}

		solDrifted := "import Challenge\nnamespace Solution\ntheorem param_goal (n : Nat) (_h : n > 0) : n + 0 = n := Nat.add_zero n\nend Solution\n"
		out3, err3 := compileAndAudit(t, chal, solDrifted, "param_goal", "")
		code3, _ := parseReject(out3)
		if err3 == nil || code3 != "STATEMENT_DRIFT" {
			t.Fatalf("expected STATEMENT_DRIFT for weakened parameterized def goal, got err=%v code=%q out=%s", err3, code3, out3)
		}
	})
}

func TestT04IncludeStrCanaryBlockedPreCompileAndInsideBwrap(t *testing.T) {
	ctx := context.Background()
	homeDir, err := os.UserHomeDir()
	if err != nil {
		t.Fatal(err)
	}
	canaryFile, err := os.CreateTemp(homeDir, ".ar-t04-include-canary-*")
	if err != nil {
		t.Fatalf("create canary: %v", err)
	}
	canaryPath := canaryFile.Name()
	t.Cleanup(func() { _ = os.Remove(canaryPath) })
	const secretPayload = "AR_T04_INCLUDE_STR_CANARY_SECRET"
	if _, err := canaryFile.WriteString(secretPayload); err != nil {
		_ = canaryFile.Close()
		t.Fatal(err)
	}
	if err := canaryFile.Close(); err != nil {
		t.Fatal(err)
	}

	// 1. Pre-compile Verify() screening rejects include_str before Lean runs.
	tmp := t.TempDir()
	chal := filepath.Join(tmp, "Challenge.lean")
	solDir := filepath.Join(tmp, "Solution")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	solSrc := fmt.Sprintf("import Challenge\ndef leaked : String := include_str %q\ntheorem ok_t : 1 = 1 := rfl\n", canaryPath)
	if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte(solSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	rec, verr := verifyControl(t, ctx, Options{
		ChallengePath: chal,
		SolutionPath:  solDir,
		TargetDecl:    "ok_t",
		LeanRoot:      filepath.Join(tmp, "nonexistent_lean_root"),
	})
	if verr == nil || rec.Status != "rejected" || rec.FailureCode != "FORBIDDEN_CONSTRUCT" || !strings.Contains(rec.FailureDetail, "include_str") {
		t.Fatalf("expected pre-compile FORBIDDEN_CONSTRUCT for include_str, got err=%v receipt=%+v", verr, rec)
	}

	// 2. Defense-in-depth: directly compiling include_str on the host canary inside minimal-root bwrap
	// MUST fail with ENOENT and never leak the secret payload.
	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	leanBin, _, toolchainDir, err := resolveToolchainBins(leanRoot)
	if err != nil {
		t.Fatalf("resolveToolchainBins: %v", err)
	}
	bwrapBin, err := resolveBwrapBin("")
	if err != nil {
		t.Fatalf("resolveBwrapBin: %v", err)
	}
	srcDir := filepath.Join(tmp, "bwrap_src")
	oleanDir := filepath.Join(tmp, "bwrap_olean")
	tmpSub := filepath.Join(tmp, "bwrap_tmp")
	for _, d := range []string{srcDir, oleanDir, tmpSub} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	probeFile := filepath.Join(srcDir, "Probe.lean")
	probeSrc := fmt.Sprintf("def leaked : String := include_str %q\n", canaryPath)
	if err := os.WriteFile(probeFile, []byte(probeSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	lp, sysroot, mathlibDirs, err := buildLeanPath(ctx, bwrapBin, leanBin, toolchainDir, leanRoot, tmp, []string{oleanDir}, tmpSub)
	if err != nil {
		t.Fatal(err)
	}
	baseRO := append([]string{toolchainDir}, mathlibDirs...)
	out, cerr := runSandboxedTool(ctx, bwrapBin, sandboxSpec{
		WorkRoot: tmp, WorkDir: srcDir, TmpDir: tmpSub, LeanPath: lp, Sysroot: sysroot,
		ROBind: append(append([]string{}, baseRO...), srcDir), RWBind: []string{oleanDir, tmpSub},
	}, leanBin, "--root="+srcDir, "-o", filepath.Join(oleanDir, "Probe.olean"), probeFile)
	if cerr == nil {
		t.Fatalf("expected include_str on host canary to fail inside bwrap, succeeded: %s", out)
	}
	if strings.Contains(out, secretPayload) {
		t.Fatalf("include_str leaked host canary inside bwrap: %s", out)
	}
	low := strings.ToLower(out)
	if !strings.Contains(low, "no such file or directory") && !strings.Contains(low, "does not exist") {
		t.Fatalf("expected ENOENT failure for include_str inside bwrap, got: %s", out)
	}
}

func TestT04OutputLimitClassificationAndFDPinnedIO(t *testing.T) {
	ctx := context.Background()
	bwrapBin, err := resolveBwrapBin("")
	if err != nil {
		t.Fatalf("resolveBwrapBin: %v", err)
	}
	tmp := t.TempDir()
	sbTmp := filepath.Join(tmp, "sb_tmp")
	if err := os.MkdirAll(sbTmp, 0o755); err != nil {
		t.Fatal(err)
	}

	// 1. Direct >2 MiB output from sandboxed child MUST return outputLimitError (NOT sandboxFailureError).
	spec := sandboxSpec{
		WorkRoot: tmp,
		WorkDir:  sbTmp,
		TmpDir:   sbTmp,
		RWBind:   []string{sbTmp},
	}
	_, runErr := runSandboxedTool(ctx, bwrapBin, spec, "/usr/bin/python3", "-c",
		"import sys; sys.stdout.write('A' * (3 * 1024 * 1024)); sys.stdout.flush()")
	if !isOutputLimitError(runErr) {
		t.Fatalf("expected outputLimitError for >2 MiB output, got %v (isSandboxError=%v)", runErr, isSandboxError(runErr))
	}
	if isSandboxError(runErr) {
		t.Fatalf("outputLimitError must NOT be misclassified as sandboxFailureError: %v", runErr)
	}

	// 2. End-to-end Verify() with a Lean file producing >2 MiB of compile output MUST classify as
	// COMPILE_ERROR with FailureDetail == "output_limit_exceeded" and SandboxEnforced == true.
	leanRoot, err := FindLeanRoot("")
	if err != nil {
		t.Fatalf("FindLeanRoot: %v", err)
	}
	chal := filepath.Join(tmp, "Challenge.lean")
	solDir := filepath.Join(tmp, "Solution")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Construct a Lean file with no forbidden keywords whose `#check` output exceeds 2 MiB cleanly.
	var noisy strings.Builder
	noisy.WriteString("import Challenge\n")
	bigLit := strings.Repeat("X", 200*1024)
	for i := 0; i < 16; i++ {
		fmt.Fprintf(&noisy, "#check \"%s\"\n", bigLit)
	}
	noisy.WriteString("theorem ok_t : 1 = 1 := rfl\n")
	if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte(noisy.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	rec, verr := verifyControl(t, ctx, Options{
		ChallengePath: chal,
		SolutionPath:  solDir,
		TargetDecl:    "ok_t",
		LeanRoot:      leanRoot,
		ReceiptPath:   filepath.Join(tmp, "out", "noisy_receipt.json"),
	})
	if verr == nil || rec.Status != "rejected" || rec.FailureCode != "COMPILE_ERROR" || rec.FailureDetail != "output_limit_exceeded" || !rec.SandboxEnforced {
		t.Fatalf("expected COMPILE_ERROR:output_limit_exceeded with SandboxEnforced=true, got err=%v receipt=%+v", verr, rec)
	}

	// 3. FD-pinned atomic write leaves no stray temp files and rejects symlinks.
	nestedOut := filepath.Join(tmp, "atomic_dir", "sub", "file.json")
	if err := writeFileAtomicRoot(nestedOut, []byte("{\"ok\":true}\n"), 0o644, "test_atomic"); err != nil {
		t.Fatalf("writeFileAtomicRoot failed: %v", err)
	}
	got, _, err := readRegularFileNoFollow(nestedOut, 1024, "test_atomic")
	if err != nil || string(got) != "{\"ok\":true}\n" {
		t.Fatalf("readRegularFileNoFollow mismatch: err=%v got=%q", err, string(got))
	}
	ents, err := os.ReadDir(filepath.Dir(nestedOut))
	if err != nil || len(ents) != 1 || ents[0].Name() != "file.json" {
		t.Fatalf("expected only file.json after atomic write, got err=%v ents=%v", err, ents)
	}
	symLeaf := filepath.Join(filepath.Dir(nestedOut), "sym.json")
	if err := os.Symlink(nestedOut, symLeaf); err != nil {
		t.Fatal(err)
	}
	if err := writeFileAtomicRoot(symLeaf, []byte("x"), 0o644, "test_sym"); err == nil {
		t.Fatalf("expected writeFileAtomicRoot to reject symlink leaf")
	}
	if _, _, err := readRegularFileNoFollow(symLeaf, 1024, "test_sym"); err == nil {
		t.Fatalf("expected readRegularFileNoFollow to reject symlink leaf")
	}
}

func TestT04ForgedBwrapStderrPrefixCannotDefeatOutputLimitOrTimeout(t *testing.T) {
	ctx := context.Background()
	bwrapBin, err := resolveBwrapBin("")
	if err != nil {
		t.Fatalf("resolveBwrapBin: %v", err)
	}
	tmp := t.TempDir()
	sbTmp := filepath.Join(tmp, "sb_tmp")
	if err := os.MkdirAll(sbTmp, 0o755); err != nil {
		t.Fatal(err)
	}
	spec := sandboxSpec{
		WorkRoot: tmp,
		WorkDir:  sbTmp,
		TmpDir:   sbTmp,
		RWBind:   []string{sbTmp},
	}

	// 1. Exact P1-1 repro: hostile child writes "bwrap: forged\n" to stderr, exceeds 2 MiB on stderr,
	// and stays alive until output-cap cancellation fires. MUST return outputLimitError (NOT sandboxFailureError)
	// and classify as COMPILE_ERROR:output_limit_exceeded.
	t.Run("forged_bwrap_prefix_with_stderr_overflow", func(t *testing.T) {
		out, runErr := runSandboxedTool(ctx, bwrapBin, spec, "/usr/bin/python3", "-c",
			"import sys, time; sys.stderr.write('bwrap: forged\\n' + 'B' * (3 * 1024 * 1024)); sys.stderr.flush(); time.sleep(30)")
		if !isOutputLimitError(runErr) {
			t.Fatalf("expected outputLimitError when child writes forged bwrap prefix + >2 MiB stderr, got %T: %v", runErr, runErr)
		}
		if isSandboxError(runErr) {
			t.Fatalf("forged bwrap stderr prefix must NOT cause sandboxFailureError: %v", runErr)
		}
		code, detail := classifySandboxedFailure("Solution.Main", out, runErr)
		if code != "COMPILE_ERROR" || detail != "output_limit_exceeded" {
			t.Fatalf("classifySandboxedFailure = (%q, %q), want (COMPILE_ERROR, output_limit_exceeded)", code, detail)
		}
	})

	// 2. Hostile child writes "bwrap: forged\n" to stderr and exits 1 (no overflow) -> normal exit error, NOT sandboxFailureError.
	t.Run("forged_bwrap_prefix_with_nonzero_exit", func(t *testing.T) {
		_, runErr := runSandboxedTool(ctx, bwrapBin, spec, "/bin/sh", "-c", "echo 'bwrap: forged' >&2; exit 1")
		if runErr == nil {
			t.Fatalf("expected non-zero exit error")
		}
		if isSandboxError(runErr) || isOutputLimitError(runErr) {
			t.Fatalf("forged bwrap stderr on normal exit 1 must NOT be sandboxFailureError or outputLimitError: %T: %v", runErr, runErr)
		}
	})

	// 3. Hostile child writes "bwrap: forged\n" to stderr and hangs past context deadline -> NOT sandboxFailureError.
	t.Run("forged_bwrap_prefix_with_context_timeout", func(t *testing.T) {
		shortCtx, cancel := context.WithTimeout(ctx, 250*time.Millisecond)
		defer cancel()
		_, runErr := runSandboxedTool(shortCtx, bwrapBin, spec, "/bin/sh", "-c", "echo 'bwrap: forged' >&2; sleep 10")
		if runErr == nil {
			t.Fatalf("expected timeout error")
		}
		if isSandboxError(runErr) {
			t.Fatalf("forged bwrap stderr on context timeout must NOT be misclassified as sandboxFailureError: %v", runErr)
		}
	})

	// 4. End-to-end Verify() where a Lean module emits a line starting with "bwrap: forged" and >2 MiB output
	// MUST still produce COMPILE_ERROR:output_limit_exceeded with SandboxEnforced=true.
	t.Run("verify_forged_bwrap_prefix_with_overflow", func(t *testing.T) {
		leanRoot, err := FindLeanRoot("")
		if err != nil {
			t.Fatalf("FindLeanRoot: %v", err)
		}
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		var noisy strings.Builder
		noisy.WriteString("import Challenge\n")
		noisy.WriteString("#check \"\\nbwrap: forged\\n\"\n")
		bigLit := strings.Repeat("Z", 200*1024)
		for i := 0; i < 16; i++ {
			fmt.Fprintf(&noisy, "#check \"%s\"\n", bigLit)
		}
		noisy.WriteString("theorem ok_t : 1 = 1 := rfl\n")
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte(noisy.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, verr := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "ok_t",
			LeanRoot:      leanRoot,
			ReceiptPath:   filepath.Join(tmp, "out", "forged_receipt.json"),
		})
		if verr == nil || rec.Status != "rejected" || rec.FailureCode != "COMPILE_ERROR" || rec.FailureDetail != "output_limit_exceeded" || !rec.SandboxEnforced {
			t.Fatalf("expected COMPILE_ERROR:output_limit_exceeded with SandboxEnforced=true, got err=%v receipt=%+v", verr, rec)
		}
	})
}
