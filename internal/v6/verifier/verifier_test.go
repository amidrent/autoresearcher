package verifier

import (
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"context"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func verifyControl(t *testing.T, ctx context.Context, o Options) (Receipt, error) {
	t.Helper()
	path, err := filepath.EvalSymlinks(o.ChallengePath)
	if err != nil {
		t.Fatal(err)
	}
	k := testkeys.New(t)
	o.Clearance = k.Config
	o.Track = "track0"
	o.ProblemID = "control"
	params := map[string]any{}
	if o.ChallengeDecl != "" {
		params["challenge_decl"] = o.ChallengeDecl
	}
	k.Issue(t, novelty.Request{Config: k.Config, Track: o.Track, ProblemID: o.ProblemID, Kind: novelty.Lean, TargetDecl: o.TargetDecl, Path: path, Params: params})
	if hint := os.Getenv("AR_V6_TEST_LEAN_ROOT"); hint != "" && strings.HasSuffix(o.LeanRoot, "verification/lean") {
		o.LeanRoot = hint
	}
	return Verify(ctx, o)
}

func TestRefutationExpectedModuleGrammar(t *testing.T) {
	const header = "import Init\nimport Mathlib.Data.Nat.Notation\n\n"
	const decl = "def V6Expected : Prop := ¬ (False)\n"
	if got, ok := refutationStatement(header + decl); !ok || got != "False" {
		t.Fatal(got, ok)
	}
	for _, bad := range []string{decl, header + "-- " + decl, header + "/- " + decl + "-/\n", header + decl + decl,
		header + decl + "-- trailing\n", header + decl + "\n", header + "\n" + decl,
		"import Init -- comment\n\n" + decl, "import A..B\n\n" + decl, "import Init; import A\n\n" + decl,
		"import Init\naxiom fake : False\n\n" + decl, header + "@[simp] " + decl,
		strings.Replace(header+decl, "False", "False) def other := (True", 1)} {
		if _, ok := refutationStatement(bad); ok {
			t.Fatalf("accepted %q", bad)
		}
	}
}

func TestRefutationLimits(t *testing.T) {
	args := strings.Join(buildBwrapArgs(sandboxSpec{StatusFD: 3, limits: replayLimits{19, 8 << 30}}, "/opt/lean/bin/leanchecker", "Challenge"), " ")
	for _, want := range []string{"--unshare-net", "--unshare-pid", "--new-session", "--die-with-parent", "--json-status-fd 3", "-- /usr/bin/prlimit --cpu=19:19 --as=8589934592:8589934592 -- /opt/lean/bin/leanchecker Challenge"} {
		if !strings.Contains(args, want) {
			t.Fatal(args)
		}
	}
	if _, err := VerifyRefutation(t.Context(), RefutationOptions{}); err == nil {
		t.Fatal("unbound refutation")
	}
}

func TestMissingBwrapFailsClosed(t *testing.T) {
	ctx := context.Background()
	workRoot := t.TempDir()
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

func hasArgPair(args []string, flag, val string) bool {
	for i := 0; i+1 < len(args); i++ {
		if args[i] == flag && args[i+1] == val {
			return true
		}
	}
	return false
}

func hasArgTriple(args []string, flag, a, b string) bool {
	for i := 0; i+2 < len(args); i++ {
		if args[i] == flag && args[i+1] == a && args[i+2] == b {
			return true
		}
	}
	return false
}

func hasEnvPair(args []string, key, val string) bool {
	return hasArgTriple(args, "--setenv", key, val)
}

func hasEnvKey(args []string, key string) bool {
	return hasArgPair(args, "--setenv", key)
}

func TestP01ScrubbedEnvAndPreCompileScreening(t *testing.T) {
	t.Setenv("AR_V6_SECRET_CANARY", "super-secret-value")
	t.Setenv("LEAN_NUM_THREADS", "4")
	homeDir, err := os.UserHomeDir()
	if err != nil {
		t.Fatal(err)
	}

	args := buildBwrapArgs(sandboxSpec{
		WorkRoot: "/tmp/work",
		WorkDir:  "/tmp/work/src",
		TmpDir:   "/tmp/work/tmp",
		LeanPath: "/tmp/leanpath",
		Sysroot:  "/tmp/sysroot",
		ROBind:   []string{"/", "/home", homeDir, "/etc", "/tmp/work/src"},
		RWBind:   []string{"/tmp/work/tmp"},
	}, "/opt/lean/bin/lean", "--version")

	if hasArgTriple(args, "--ro-bind", "/", "/") {
		t.Fatalf("buildBwrapArgs MUST NOT contain --ro-bind / /: %v", args)
	}
	if !hasArgPair(args, "--tmpfs", "/") {
		t.Fatalf("buildBwrapArgs missing --tmpfs /: %v", args)
	}
	if !hasArgTriple(args, "--ro-bind", "/usr", "/usr") {
		t.Fatalf("buildBwrapArgs missing --ro-bind /usr /usr: %v", args)
	}
	if !hasArgTriple(args, "--ro-bind-try", "/etc/ld.so.cache", "/etc/ld.so.cache") {
		t.Fatalf("buildBwrapArgs missing /etc/ld.so.cache bind: %v", args)
	}
	if !hasArgTriple(args, "--ro-bind-try", "/etc/ld.so.conf", "/etc/ld.so.conf") {
		t.Fatalf("buildBwrapArgs missing /etc/ld.so.conf bind: %v", args)
	}
	for _, forbidden := range []string{"/", "/home", homeDir, "/etc"} {
		if hasArgTriple(args, "--ro-bind", forbidden, forbidden) || hasArgTriple(args, "--bind", forbidden, forbidden) {
			t.Fatalf("buildBwrapArgs bound forbidden host path %q: %v", forbidden, args)
		}
	}
	if !hasArgTriple(args, "--ro-bind", "/tmp/work/src", "/tmp/work/src") {
		t.Fatalf("buildBwrapArgs missing stage ROBind: %v", args)
	}
	if !hasEnvPair(args, "LAKE_NO_CACHE", "true") ||
		!hasEnvPair(args, "TMPDIR", "/tmp/work/tmp") ||
		!hasEnvPair(args, "HOME", "/tmp/work/tmp") ||
		!hasEnvPair(args, "LEAN_PATH", "/tmp/leanpath") ||
		!hasEnvPair(args, "LEAN_SYSROOT", "/tmp/sysroot") ||
		!hasEnvPair(args, "LEAN_NUM_THREADS", "4") {
		t.Fatalf("buildBwrapArgs missing expected scrubbed env pairs: %v", args)
	}
	if hasEnvKey(args, "AR_V6_SECRET_CANARY") {
		t.Fatalf("buildBwrapArgs leaked host secret env var: %v", args)
	}
	foundNewSession := false
	foundClearEnv := false
	for _, a := range args {
		if a == "--new-session" {
			foundNewSession = true
		}
		if a == "--clearenv" {
			foundClearEnv = true
		}
	}
	if !foundNewSession || !foundClearEnv {
		t.Fatalf("buildBwrapArgs missing --new-session or --clearenv: %v", args)
	}

	// Validate LEAN_NUM_THREADS regex ^[1-9][0-9]{0,2}$ rejects malformed values.
	for _, bad := range []string{"0", "-1", "01", "1000", "4;id", "abc"} {
		t.Setenv("LEAN_NUM_THREADS", bad)
		badArgs := buildBwrapArgs(sandboxSpec{TmpDir: "/tmp/work/tmp"}, "/usr/bin/env")
		if hasEnvKey(badArgs, "LEAN_NUM_THREADS") {
			t.Fatalf("buildBwrapArgs accepted invalid LEAN_NUM_THREADS=%q: %v", bad, badArgs)
		}
	}
	for _, good := range []string{"1", "16", "999"} {
		t.Setenv("LEAN_NUM_THREADS", good)
		goodArgs := buildBwrapArgs(sandboxSpec{TmpDir: "/tmp/work/tmp"}, "/usr/bin/env")
		if !hasEnvPair(goodArgs, "LEAN_NUM_THREADS", good) {
			t.Fatalf("buildBwrapArgs dropped valid LEAN_NUM_THREADS=%q: %v", good, goodArgs)
		}
	}

	// Verify run_cmd / #eval / partial are rejected BEFORE compilation (even with nonexistent leanRoot!).
	tmp := t.TempDir()
	chal := filepath.Join(tmp, "Challenge.lean")
	solDir := filepath.Join(tmp, "Solution")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\nrun_cmd IO.println \"pwn\"\ntheorem t : 1 = 1 := rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rec, err := verifyControl(t, context.Background(), Options{
		ChallengePath: chal,
		SolutionPath:  solDir,
		TargetDecl:    "t",
		LeanRoot:      filepath.Join(tmp, "nonexistent_lean_root"),
	})
	if err == nil || rec.Status != "rejected" || rec.FailureCode != "FORBIDDEN_CONSTRUCT" {
		t.Fatalf("expected pre-compilation FORBIDDEN_CONSTRUCT, got err=%v receipt=%+v", err, rec)
	}
}

func TestP16SymlinkAndAncestorChainRejected(t *testing.T) {
	tmp := t.TempDir()
	outside := filepath.Join(tmp, "outside.lean")
	if err := os.WriteFile(outside, []byte("theorem leaked : 1 = 1 := rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	chal := filepath.Join(tmp, "Challenge.lean")
	if err := os.WriteFile(chal, []byte("namespace Challenge\ndef leaked : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	solDir := filepath.Join(tmp, "Solution")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(solDir, "Main.lean")); err != nil {
		t.Fatal(err)
	}
	rec, err := verifyControl(t, context.Background(), Options{
		ChallengePath: chal,
		SolutionPath:  solDir,
		TargetDecl:    "leaked",
	})
	if err == nil || rec.Status != "rejected" || rec.FailureCode != "FORBIDDEN_CONSTRUCT" {
		t.Fatalf("expected symlink rejection, got err=%v receipt=%+v", err, rec)
	}

	// Ancestor-chain symlink (tmp/link_dir/Challenge.lean and tmp/link_dir/out/receipt.json) MUST be rejected!
	realDir := filepath.Join(tmp, "real_dir")
	if err := os.MkdirAll(realDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(realDir, "Challenge.lean"), []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	realSol := filepath.Join(tmp, "real_sol")
	if err := os.MkdirAll(realSol, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(realSol, "Main.lean"), []byte("import Challenge\ntheorem ok_t : 1 = 1 := rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	linkDir := filepath.Join(tmp, "link_dir")
	if err := os.Symlink(realDir, linkDir); err != nil {
		t.Fatal(err)
	}
	recAnc, errAnc := verifyControl(t, context.Background(), Options{
		ChallengePath: filepath.Join(linkDir, "Challenge.lean"),
		SolutionPath:  realSol,
		TargetDecl:    "ok_t",
	})
	if errAnc == nil || recAnc.Status != "rejected" || recAnc.FailureCode != "FORBIDDEN_CONSTRUCT" {
		t.Fatalf("expected ancestor symlink rejection on challenge, got err=%v receipt=%+v", errAnc, recAnc)
	}

	recOut, errOut := verifyControl(t, context.Background(), Options{
		ChallengePath: filepath.Join(realDir, "Challenge.lean"),
		SolutionPath:  realSol,
		TargetDecl:    "ok_t",
		ReceiptPath:   filepath.Join(linkDir, "nested", "receipt.json"),
	})
	if errOut == nil || recOut.Status != "rejected" || recOut.FailureCode != "FORBIDDEN_CONSTRUCT" {
		t.Fatalf("expected ancestor symlink rejection on receipt out path, got err=%v receipt=%+v", errOut, recOut)
	}

	// P1-6: copyFileStrict MUST reject ancestor-chain symlinks on BOTH src (.olean) and dst!
	if err := os.WriteFile(filepath.Join(realDir, "Main.olean"), []byte("fake-olean"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := copyFileStrict(filepath.Join(linkDir, "Main.olean"), filepath.Join(tmp, "copied.olean"), 0o444); err == nil || !strings.Contains(err.Error(), "symlink") {
		t.Fatalf("expected copyFileStrict to reject symlinked src ancestor chain, got err=%v", err)
	}
	if err := copyFileStrict(filepath.Join(realDir, "Main.olean"), filepath.Join(linkDir, "copied.olean"), 0o444); err == nil || !strings.Contains(err.Error(), "symlink") {
		t.Fatalf("expected copyFileStrict to reject symlinked dst ancestor chain, got err=%v", err)
	}
}

func TestT04PreCompileRejectsSameLineInitializeAndIncludeStr(t *testing.T) {
	ctx := context.Background()
	for _, tc := range []struct {
		name       string
		solSrc     string
		wantDetail string
	}{
		{"same_line_initialize", "import Challenge\ndef x := 1 initialize IO.println \"pwn\"\ntheorem ok_t : 1 = 1 := rfl\n", "meta_exec"},
		{"include_str", "import Challenge\ndef leaked : String := include_str \"/etc/passwd\"\ntheorem ok_t : 1 = 1 := rfl\n", "include_str"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			chal := filepath.Join(tmp, "Challenge.lean")
			solDir := filepath.Join(tmp, "Solution")
			if err := os.MkdirAll(solDir, 0o755); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte(tc.solSrc), 0o644); err != nil {
				t.Fatal(err)
			}
			rec, err := verifyControl(t, ctx, Options{
				ChallengePath: chal,
				SolutionPath:  solDir,
				TargetDecl:    "ok_t",
				LeanRoot:      filepath.Join(tmp, "nonexistent_lean_root"),
			})
			if err == nil || rec.Status != "rejected" || rec.FailureCode != "FORBIDDEN_CONSTRUCT" || !strings.Contains(rec.FailureDetail, tc.wantDetail) {
				t.Fatalf("%s: expected pre-compile FORBIDDEN_CONSTRUCT (%s), got err=%v receipt=%+v", tc.name, tc.wantDetail, err, rec)
			}
		})
	}
}

func TestT04InterpolatedSorryAndChallengeSorryRejected(t *testing.T) {
	ctx := context.Background()

	t.Run("sorry_inside_interpolated_string_in_solution", func(t *testing.T) {
		tmp := t.TempDir()
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\ndef sneaky : String := s!\"{(sorry : Nat)}\"\ntheorem ok_t : 1 = 1 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "ok_t",
			LeanRoot:      filepath.Join(tmp, "nonexistent_lean_root"),
		})
		if err == nil || rec.Status != "rejected" || rec.FailureCode != "SORRY_DETECTED" {
			t.Fatalf("expected SORRY_DETECTED for s!\"{sorry}\", got err=%v receipt=%+v", err, rec)
		}
	})

	t.Run("sorry_inside_challenge_rejected_unconditionally", func(t *testing.T) {
		tmp := t.TempDir()
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("namespace Challenge\ntheorem ok_t : 1 = 1 := by sorry\nend Challenge\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\ntheorem ok_t : 1 = 1 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "ok_t",
			LeanRoot:      filepath.Join(tmp, "nonexistent_lean_root"),
		})
		if err == nil || rec.Status != "rejected" || rec.FailureCode != "SORRY_DETECTED" {
			t.Fatalf("expected SORRY_DETECTED for sorry in Challenge.lean, got err=%v receipt=%+v", err, rec)
		}
	})

	t.Run("meta_exec_inside_challenge_rejected_unconditionally", func(t *testing.T) {
		tmp := t.TempDir()
		chal := filepath.Join(tmp, "Challenge.lean")
		solDir := filepath.Join(tmp, "Solution")
		if err := os.MkdirAll(solDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(chal, []byte("namespace Challenge\ndef x := 1 initialize IO.println \"pwn\"\ndef ok_t : Prop := 1 = 1\nend Challenge\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(solDir, "Main.lean"), []byte("import Challenge\ntheorem ok_t : 1 = 1 := rfl\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		rec, err := verifyControl(t, ctx, Options{
			ChallengePath: chal,
			SolutionPath:  solDir,
			TargetDecl:    "ok_t",
			LeanRoot:      filepath.Join(tmp, "nonexistent_lean_root"),
		})
		if err == nil || rec.Status != "rejected" || rec.FailureCode != "FORBIDDEN_CONSTRUCT" {
			t.Fatalf("expected FORBIDDEN_CONSTRUCT for initialize in Challenge.lean, got err=%v receipt=%+v", err, rec)
		}
	})
}

func TestT04ReceiptOverlapAndHardlinkRejectedBeforeWrite(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	chalContent := "namespace Challenge\ndef ok_t : Prop := 1 = 1\nend Challenge\n"
	solContent := "import Challenge\ntheorem ok_t : 1 = 1 := rfl\n"

	chal := filepath.Join(tmp, "Challenge.lean")
	solDir := filepath.Join(tmp, "Solution")
	solMain := filepath.Join(solDir, "Main.lean")
	if err := os.MkdirAll(solDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(chal, []byte(chalContent), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(solMain, []byte(solContent), 0o644); err != nil {
		t.Fatal(err)
	}
	chalHardlink := filepath.Join(tmp, "challenge_hardlink.json")
	if err := os.Link(chal, chalHardlink); err != nil {
		t.Fatalf("os.Link challenge: %v", err)
	}
	solHardlink := filepath.Join(tmp, "solution_hardlink.json")
	if err := os.Link(solMain, solHardlink); err != nil {
		t.Fatalf("os.Link solution: %v", err)
	}

	fakeLeanRoot := filepath.Join(tmp, "fake_lean_root")
	if err := os.MkdirAll(fakeLeanRoot, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(fakeLeanRoot, "lakefile.toml"), []byte("name = \"test\"\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	cases := []struct {
		name        string
		receiptPath string
	}{
		{"challenge_direct", chal},
		{"challenge_hardlink", chalHardlink},
		{"solution_direct", solMain},
		{"solution_dir_child", filepath.Join(solDir, "receipt.json")},
		{"solution_hardlink", solHardlink},
		{"inside_lean_root", filepath.Join(fakeLeanRoot, "nested", "receipt.json")},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			rec, err := verifyControl(t, ctx, Options{
				ChallengePath: chal,
				SolutionPath:  solDir,
				TargetDecl:    "ok_t",
				ReceiptPath:   tc.receiptPath,
				LeanRoot:      fakeLeanRoot,
			})
			if err == nil || rec.Status != "rejected" || rec.FailureCode != "FORBIDDEN_CONSTRUCT" {
				t.Fatalf("%s: expected FORBIDDEN_CONSTRUCT overlap rejection, got err=%v receipt=%+v", tc.name, err, rec)
			}
			gotChal, rerr := os.ReadFile(chal)
			if rerr != nil || string(gotChal) != chalContent {
				t.Fatalf("%s: Challenge.lean was modified! err=%v got=%q", tc.name, rerr, string(gotChal))
			}
			gotSol, rerr := os.ReadFile(solMain)
			if rerr != nil || string(gotSol) != solContent {
				t.Fatalf("%s: Solution/Main.lean was modified! err=%v got=%q", tc.name, rerr, string(gotSol))
			}
			if tc.name == "inside_lean_root" {
				if _, serr := os.Stat(filepath.Join(fakeLeanRoot, "nested")); !os.IsNotExist(serr) {
					t.Fatalf("expected nested dir inside LeanRoot never to be created, stat err=%v", serr)
				}
			}
		})
	}
}

func TestT04FDPinnedAtomicIO(t *testing.T) {
	tmp := t.TempDir()
	// FD-pinned atomic write leaves no stray temp files and rejects symlinks.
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

func TestT05StaticLexerHardening(t *testing.T) {
	t.Run("unicode_bang_question_guillemet_ident_prev_blocks_char_and_raw_desync", func(t *testing.T) {
		desyncCases := []struct {
			name string
			src  string
		}{
			{"unicode_greek_prime", "def α' := 1\ndef s := \"'\"\n#eval IO.println \"pwn\""},
			{"unicode_subscript_prime", "def x₁' := 1\ndef s := \"'\"\n#eval IO.println \"pwn\""},
			{"bang_ident_prime", "def f!' := 1\ndef s := \"'\"\n#eval IO.println \"pwn\""},
			{"question_ident_prime", "def p?' := 1\ndef s := \"'\"\n#eval IO.println \"pwn\""},
			{"guillemet_ident_prime", "def «id»' := 1\ndef s := \"'\"\n#eval IO.println \"pwn\""},
			{"unicode_raw_string_desync", "def αr := 1\ndef x := αr\"a\" #eval IO.println \"pwn\""},
			{"bang_raw_string_desync", "def x := f!r\"a\" #eval IO.println \"pwn\""},
			{"question_raw_string_desync", "def x := p?r\"a\" #eval IO.println \"pwn\""},
			{"guillemet_raw_string_desync", "def x := «id»r\"a\" #eval IO.println \"pwn\""},
		}
		for _, tc := range desyncCases {
			t.Run(tc.name, func(t *testing.T) {
				_, forb := ScanStaticForbidden(tc.src)
				if !slices.Contains(forb, "meta_exec") {
					t.Fatalf("%s bypassed static scanner: forb=%v", tc.name, forb)
				}
			})
		}
	})

	t.Run("guillemet_unwrapped_forbidden_rules_and_new_axiom_constants", func(t *testing.T) {
		cases := []struct {
			name      string
			src       string
			wantLabel string
		}{
			{"guillemet_command_elab", `@[«command_elab» myCmd] def f := 1`, "meta_attr"},
			{"guillemet_scoped_term_elab", `@[scoped «term_elab» myTerm] def f := 1`, "meta_attr"},
			{"guillemet_sorryAx", `theorem t : False := «sorryAx» False false`, "sorry_ax"},
			{"plain_sorryAx", `theorem t : False := sorryAx False false`, "sorry_ax"},
			{"lean_ofReduceBool", `def x := Lean.ofReduceBool`, "of_reduce_bool"},
			{"bare_ofReduceBool", `def x := ofReduceBool`, "of_reduce_bool"},
			{"guillemet_ofReduceBool", `def x := «Lean».«ofReduceBool»`, "of_reduce_bool"},
			{"lean_trustCompiler", `def x := Lean.trustCompiler`, "trust_compiler"},
			{"bare_trustCompiler", `def x := trustCompiler`, "trust_compiler"},
			{"guillemet_trustCompiler", `def x := «Lean».«trustCompiler»`, "trust_compiler"},
			{"guillemet_implemented_by", `@[«implemented_by» foo] def bar := 1`, "implemented_by"},
			{"guillemet_extern", `@[«extern» "c_fn"] opaque f : Nat`, "extern"},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				_, forb := ScanStaticForbidden(tc.src)
				if !slices.Contains(forb, tc.wantLabel) {
					t.Fatalf("%s: ScanStaticForbidden(%q) = %v, want %q", tc.name, tc.src, forb, tc.wantLabel)
				}
			})
		}
	})

	t.Run("multiline_multiarg_and_all_brace_interp_forbidden_scan", func(t *testing.T) {
		for _, src := range []string{
			"dbg_trace\n  \"{sorry}\"",
			"throwErrorAt stx \"{sorry}\"",
			"throwErrorAt stx\n  \"{admit}\"",
			"logInfoAt stx \"{sorry}\"",
			"logWarning\n  \"{sorry}\"",
		} {
			sc, _ := ScanStaticForbidden(src)
			if sc < 1 {
				t.Fatalf("expected sorryCount >= 1 for %q, got %d", src, sc)
			}
		}
		allBraceCases := []struct {
			name      string
			src       string
			wantLabel string
		}{
			{"multiline_dbg_trace_native_decide", "dbg_trace\n  \"{native_decide}\"", "native_decide"},
			{"throwErrorAt_include_str", `throwErrorAt stx "{include_str \"/etc/passwd\"}"`, "include_str"},
			{"custom_macro_sorryAx", `def x := customMacro "{sorryAx False false}"`, "sorry_ax"},
			{"custom_macro_ofReduceBool", `def x := customMacro "{Lean.ofReduceBool}"`, "of_reduce_bool"},
			{"custom_macro_trustCompiler", `def x := customMacro "{Lean.trustCompiler}"`, "trust_compiler"},
			{"unbalanced_brace_string_does_not_hide_eval", "def x := \"{\"\n#eval IO.println \"pwn\"", "meta_exec"},
		}
		for _, tc := range allBraceCases {
			t.Run(tc.name, func(t *testing.T) {
				_, forb := ScanStaticForbidden(tc.src)
				if !slices.Contains(forb, tc.wantLabel) {
					t.Fatalf("%s: got forb=%v, want %q", tc.name, forb, tc.wantLabel)
				}
			})
		}
	})

	t.Run("benign_unicode_and_literal_mentions_clean", func(t *testing.T) {
		src := `
-- sorryAx Lean.ofReduceBool Lean.trustCompiler
def α' : Char := 'a'
def note : String := "sorryAx Lean.ofReduceBool Lean.trustCompiler"
def raw : String := r#"sorryAx ofReduceBool trustCompiler"#
def esc : String := s!"\{sorryAx\} \{ofReduceBool\} \{trustCompiler\}"
`
		sc, forb := ScanStaticForbidden(src)
		if sc != 0 || len(forb) != 0 {
			t.Fatalf("benign source flagged: sorry=%d forb=%v", sc, forb)
		}
	})
}

func TestVerifyHelperFailClosed(t *testing.T) {
	dir := t.TempDir()
	chal := filepath.Join(dir, "Challenge.lean")
	if err := os.WriteFile(chal, []byte("def target : Prop := True\n"), 0600); err != nil {
		t.Fatal(err)
	}
	r := testkeys.Lean(t, chal, "target", "control")
	h := HelperOptions{Options: Options{Clearance: r.Config, ChallengePath: chal, Track: r.Track, ProblemID: r.ProblemID,
		TargetDecl: r.TargetDecl, BwrapPath: filepath.Join(dir, "missing")},
		Slug: "base", Decl: "Solution.Vault.base.fact", Source: []byte("theorem Solution.Vault.base.fact : True := trivial"),
		ExpectedType: []byte("def V6Expected : Prop := True")}
	check := func(h HelperOptions, code string) {
		t.Helper()
		rec, err := VerifyHelper(t.Context(), h)
		if err == nil || rec.FailureCode != code || rec.Status != "rejected" || rec.LeancheckerPass || rec.ComparatorPass {
			t.Fatalf("want %s, got %+v, err=%v", code, rec, err)
		}
	}
	check(h, "SANDBOX_ERROR")
	wrong := h
	wrong.Options.TargetDecl = "fact"
	check(wrong, "BLOCKED_CLEARANCE")
	for _, decl := range []string{"fact", "Other.fact", "Solution.Vault.base2.fact", "Solution.Vault.base...fact"} {
		wrong = h
		wrong.Decl = decl
		check(wrong, "STATEMENT_DRIFT")
	}
	for _, src := range []string{"run_cmd IO.println 42", "def hidden := Lean.ofReduceBool", "unsafe def x := true", "import Solution.Stale"} {
		wrong = h
		wrong.Source = []byte(src)
		check(wrong, "FORBIDDEN_CONSTRUCT")
		wrong = h
		wrong.ExpectedType = []byte(src)
		check(wrong, "FORBIDDEN_CONSTRUCT")
	}
	wrong = h
	wrong.Source = []byte("theorem Solution.Vault.base.fact : True := by sorry")
	check(wrong, "SORRY_DETECTED")
}

func TestHelperAuditProtocol(t *testing.T) {
	const decl = "Solution.Vault.base.fact"
	const ok = "V6_HELPER_AUDIT_OK|decl=" + decl + "|axioms="
	for _, out := range []string{"", "V6_AUDIT_OK|proof=" + decl + "|goal=V6Expected|axioms=", ok + "Lean.ofReduceBool", ok + "sorryAx", ok + "custom", ok + "\n" + ok, strings.Replace(ok, "base", "different", 1), "V6_REJECT:STATEMENT_DRIFT:bad\n" + ok} {
		p := verifyPipeline{helper: &HelperOptions{Decl: decl}}
		if p.handleAuditorOutcome(out, nil) == nil || p.receipt.ComparatorPass {
			t.Fatal("accepted", out)
		}
	}
	p := verifyPipeline{helper: &HelperOptions{Decl: decl}}
	if p.handleAuditorOutcome(ok+"propext,Classical.choice,Quot.sound\n", nil) != nil || !p.receipt.ComparatorPass || p.receipt.LeancheckerPass {
		t.Fatal("auditor marker should clear comparator only")
	}
}

func TestVerifierHelperEdgePaths(t *testing.T) {
	tmp := t.TempDir()
	// rejectSymlinkChain: empty, relative clean, relative symlink, absolute symlink
	if err := rejectSymlinkChain("", "empty"); err == nil {
		t.Fatal("expected empty path error")
	}
	realFile := filepath.Join(tmp, "ok.lean")
	if err := os.WriteFile(realFile, []byte("def a := 1\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	symFile := filepath.Join(tmp, "sym.lean")
	if err := os.Symlink(realFile, symFile); err != nil {
		t.Fatal(err)
	}
	if err := rejectSymlinkChain(symFile, "sym"); err == nil {
		t.Fatal("expected symlink rejection")
	}
	t.Chdir(tmp)
	if err := rejectSymlinkChain("ok.lean", "rel"); err != nil {
		t.Fatalf("clean relative path rejected: %v", err)
	}
	if err := rejectSymlinkChain("sym.lean", "rel-sym"); err == nil {
		t.Fatal("relative symlink not rejected")
	}

	// combineToolOutput & sandboxFailureDetail & classifyToolOutcome
	if got := combineToolOutput("out", "err"); got != "out\nerr" {
		t.Fatalf("combineToolOutput = %q, want out\\nerr", got)
	}
	if got := combineToolOutput("out\n", "err"); got != "out\nerr" {
		t.Fatalf("combineToolOutput newline = %q", got)
	}
	if got := combineToolOutput("out", ""); got != "out" {
		t.Fatalf("combineToolOutput empty stderr = %q", got)
	}
	if got := sandboxFailureDetail("", "comb", fmt.Errorf("err")); got != "comb" {
		t.Fatalf("sandboxFailureDetail combined = %q", got)
	}
	if got := sandboxFailureDetail("", "", fmt.Errorf("fallback")); got != "fallback" {
		t.Fatalf("sandboxFailureDetail err = %q", got)
	}
	if err := classifyToolOutcome(t.Context(), toolRunOutcome{
		statusBytes: []byte(`{"child-pid": 42}`),
		overflow:    true,
		waitErr:     fmt.Errorf("killed"),
	}); !isOutputLimitError(err) {
		t.Fatalf("expected outputLimitError, got %v", err)
	}
	if err := classifyToolOutcome(t.Context(), toolRunOutcome{
		statusBytes: nil,
		waitErr:     fmt.Errorf("exec failure"),
	}); !isSandboxError(err) {
		t.Fatalf("expected sandboxFailureError on non-ExitError, got %v", err)
	}
	if err := classifyToolOutcome(t.Context(), toolRunOutcome{
		statusBytes: nil,
		waitErr:     nil,
	}); !isSandboxError(err) {
		t.Fatalf("expected sandboxFailureError when status-fd missing, got %v", err)
	}

	// collectSolutionFiles edge cases: empty dir, hidden dir skipped, non-lean ignored, Challenge shadow
	chal := filepath.Join(tmp, "Challenge.lean")
	if err := os.WriteFile(chal, []byte("def c : Prop := True\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	chalInfo, err := os.Stat(chal)
	if err != nil {
		t.Fatal(err)
	}
	emptyDir := filepath.Join(tmp, "empty_sol")
	if err := os.MkdirAll(filepath.Join(emptyDir, ".hidden"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(emptyDir, "README.md"), []byte("ignore\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := collectSolutionFiles(chal, chalInfo, emptyDir); err == nil {
		t.Fatal("expected error for solution dir with no .lean files")
	}
	if _, err := collectSolutionFiles(chal, chalInfo, chal); err == nil {
		t.Fatal("expected shadow error when solution == Challenge.lean")
	}
	shadowDir := filepath.Join(tmp, "shadow_sol")
	if err := os.MkdirAll(shadowDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(shadowDir, "Challenge.lean"), []byte("def fake := 1\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := collectSolutionFiles(chal, chalInfo, shadowDir); err == nil {
		t.Fatal("expected shadow error for Challenge.lean inside solution dir")
	}
	if _, err := collectSolutionFiles(chal, chalInfo, filepath.Join(tmp, "missing_sol")); err == nil {
		t.Fatal("expected lstat error for missing solution")
	}
}
