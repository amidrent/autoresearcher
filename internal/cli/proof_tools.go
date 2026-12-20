package cli

import (
	"context"
	"errors"
	"flag"
	"io"
	"os"
	"path/filepath"
	"strings"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

func proofToolJSON(w io.Writer, result any) (int, error) {
	raw, err := novelty.Canonical(result)
	if err == nil {
		_, err = w.Write(append(raw, '\n'))
	}
	if err != nil {
		return 2, err
	}
	return 0, nil
}

func readSubLemmaCheck(path string) (proof.SubLemmaCheckSpec, error) {
	const limit = 1 << 20
	var spec proof.SubLemmaCheckSpec
	var raw []byte
	var err error
	if path == "-" {
		raw, err = io.ReadAll(io.LimitReader(os.Stdin, limit+1))
	} else {
		if path == "" || filepath.Clean(path) != path {
			return spec, proof.ErrUnsafePath
		}
		dir, err := proof.PinDir(filepath.Dir(path))
		if err != nil {
			return spec, err
		}
		defer dir.Close()
		raw, err = dir.ReadFile(filepath.Base(path), limit)
		if err != nil {
			return spec, err
		}
	}
	if err != nil || len(raw) > limit || proof.Decode(raw, &spec) != nil {
		return spec, errors.New("expected one bounded ar.sublemma_check.v1 object")
	}
	return spec, nil
}

// No run directory, log destination, Python binary or sandbox override. A
// falsification is a successful check, not a process execution failure.
func cmdSublemmaFalsify(ctx context.Context, args []string, cfg runConfig) (int, error) {
	fs := flag.NewFlagSet("sublemma-falsify", flag.ContinueOnError)
	fs.SetOutput(cfg.stderr)
	input := fs.String("input", "-", "ar.sublemma_check.v1 file or - for stdin")
	branch := fs.String("branch-id", "fast_pass", "controller-assigned branch")
	timeout := fs.Duration("timeout", 30*time.Second, "wall time, at most 30s")
	diagnostics := fs.Bool("include-diagnostics", false, "include warnings and unsigned kernel replay sources")
	if err := validateFlagArgs(fs, args); err != nil {
		return 2, err
	}
	if err := fs.Parse(args); err != nil {
		return 2, err
	}
	if fs.NArg() != 0 || *timeout <= 0 || *timeout > 30*time.Second {
		return 2, errors.New("sublemma-falsify takes no positional arguments; timeout must be in (0,30s]")
	}
	spec, err := readSubLemmaCheck(*input)
	if err != nil {
		return 2, err
	}
	f := proof.Falsifier{Runtime: proof.ToolRuntime{RepoRoot: cfg.repoRoot}, Timeout: *timeout}
	result, err := f.CheckDiagnostics(ctx, *branch, spec)
	if err != nil {
		return 2, err
	}
	if *diagnostics {
		return proofToolJSON(cfg.stdout, result)
	}
	return proofToolJSON(cfg.stdout, result.Screen)
}

func cmdLoogleLocal(ctx context.Context, args []string, cfg runConfig) (int, error) {
	fs := flag.NewFlagSet("loogle-local", flag.ContinueOnError)
	fs.SetOutput(cfg.stderr)
	trust := fs.String("trust-dir", "", "external trust directory")
	lean := fs.String("lean-root", "", "pinned verification/lean directory")
	build := fs.Bool("build", false, "build the offline index instead of querying it")
	query := fs.String("query", "", "Lean type pattern")
	limit := fs.Int("limit", 10, "maximum hits (1..100)")
	if err := validateFlagArgs(fs, args); err != nil {
		return 2, err
	}
	if err := fs.Parse(args); err != nil {
		return 2, err
	}
	if fs.NArg() != 0 || *trust == "" || *build == (strings.TrimSpace(*query) != "") || *limit < 1 || *limit > 100 {
		return 2, errors.New("loogle-local requires --trust-dir and exactly one of --build or --query; limit 1..100")
	}
	if *lean == "" {
		hint := ""
		if cfg.repoRoot != "" {
			hint = filepath.Join(cfg.repoRoot, "verification", "lean")
		}
		root, err := verifier.FindLeanRoot(hint)
		if err != nil {
			return 2, err
		}
		*lean = root
	}
	if *build {
		n, err := proof.BuildLocalLoogle(ctx, *trust, *lean)
		if err != nil {
			return 2, err
		}
		return proofToolJSON(cfg.stdout, map[string]int{"indexed": n})
	}
	hits, err := proof.LoogleLocal(ctx, *trust, *lean, *query, *limit)
	if err != nil {
		return 2, err
	}
	return proofToolJSON(cfg.stdout, hits)
}

func cmdMathlibSemantic(ctx context.Context, args []string, cfg runConfig) (int, error) {
	fs := flag.NewFlagSet("mathlib-semantic", flag.ContinueOnError)
	fs.SetOutput(cfg.stderr)
	trust := fs.String("trust-dir", "", "external trust directory")
	lean := fs.String("lean-root", "", "pinned verification/lean directory")
	provision := fs.Bool("provision-model", false, "download and verify the pinned ONNX embedding model")
	build := fs.Bool("build", false, "build the source-authenticated signed semantic index")
	query := fs.String("query", "", "natural-language or Lean query")
	limit := fs.Int("limit", proof.SemanticDefaultLimit(), "maximum hits (1..50)")
	hybrid := fs.Bool("hybrid", true, "merge authenticated lexical and semantic retrieval")
	if err := validateFlagArgs(fs, args); err != nil {
		return 2, err
	}
	if err := fs.Parse(args); err != nil {
		return 2, err
	}
	modes := 0
	if *provision {
		modes++
	}
	if *build {
		modes++
	}
	querying := strings.TrimSpace(*query) != ""
	if querying {
		modes++
	}
	if fs.NArg() != 0 || *trust == "" || modes != 1 || *limit < 1 || *limit > 50 || len(*query) > proof.SemanticQueryMaxBytes() {
		return 2, errors.New("mathlib-semantic requires --trust-dir and exactly one of --provision-model, --build or --query; limit 1..50")
	}
	if *provision {
		if err := proof.ProvisionEmbedModel(ctx, *trust, cfg.transport); err != nil {
			return 2, err
		}
		return proofToolJSON(cfg.stdout, map[string]any{"provisioned": true, "embed_model_sha256": proof.PinnedEmbedModelSHA256})
	}
	if *lean == "" {
		hint := ""
		if cfg.repoRoot != "" {
			hint = filepath.Join(cfg.repoRoot, "verification", "lean")
		}
		root, err := verifier.FindLeanRoot(hint)
		if err != nil {
			return 2, err
		}
		*lean = root
	}
	runtime := proof.ToolRuntime{RepoRoot: cfg.repoRoot}
	if *build {
		receipt, err := proof.BuildSemanticMathlib(ctx, runtime, *trust, *lean)
		if err != nil {
			return 2, err
		}
		return proofToolJSON(cfg.stdout, receipt)
	}
	hits, err := proof.QuerySemanticMathlib(ctx, runtime, *trust, *lean, *query, *limit, *hybrid)
	if err != nil {
		return 2, err
	}
	return proofToolJSON(cfg.stdout, hits)
}
