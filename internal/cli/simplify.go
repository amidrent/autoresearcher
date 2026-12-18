package cli

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"path/filepath"
	"strconv"
	"time"

	"autoresearcher/internal/proof"
)

func cmdProofSimplify(ctx context.Context, args []string, cfg runConfig) (int, error) {
	// The installed Domain A adapter is supplied here by the runner installer;
	// never accept a worker command or a verifier override from the run.
	return proofSimplifyWithRunner(ctx, args, cfg, nil)
}

func proofSimplifyWithRunner(ctx context.Context, args []string, cfg runConfig, runner proof.SimplifyRunner) (int, error) {
	var a admissionFlags
	o := proof.SimplifyOptions{RepoRoot: cfg.repoRoot, Runner: runner, VerifyTimeout: proof.Tier1Reserve}
	flags := flag.NewFlagSet("proof-simplify", flag.ContinueOnError)
	flags.StringVar(&o.TrustDir, "trust-dir", "", "external trust root (default: policy directory)")
	flags.StringVar(&o.LeanRoot, "lean-root", "", "verification/lean directory")
	flags.StringVar(&o.FinderFamily, "finder-family", "", "contributing finder family (default: prover)")
	flags.StringVar(&o.EditorFamily, "editor-family", "", "contributing editor family (default: prover)")
	flags.Func("verify-timeout", "verification limit in seconds or duration (default 480s)", func(value string) error {
		if _, err := strconv.ParseUint(value, 10, 32); err == nil {
			value += "s"
		}
		d, err := time.ParseDuration(value)
		if err != nil || d <= 0 || d > proof.Tier1Reserve {
			return errors.New("expected a positive duration <= 480s")
		}
		o.VerifyTimeout = d
		return nil
	})
	if err := a.parse(flags, args, cfg.stderr); err != nil {
		return 2, err
	}
	runDir, err := filepath.Abs(a.runDir)
	if err != nil {
		return 2, err
	}
	o.RunDir, o.PolicyPath = runDir, a.policy
	if o.TrustDir == "" {
		o.TrustDir = filepath.Dir(a.policy)
	}
	trust, err := filepath.Abs(o.TrustDir)
	if err != nil {
		return 2, err
	}
	o.TrustDir = trust
	// Simplify replays Stage 1–3 live admission and authenticates the complete
	// proved generation under the same exclusive lock as the one-shot guard.
	receipt, err := proof.Simplify(ctx, o)
	if err != nil {
		return 2, fmt.Errorf("proof-simplify: %w", err)
	}
	if a.json {
		err = admissionJSON(cfg.stdout, receipt)
	} else if receipt.Outcome == "pending" {
		_, err = fmt.Fprintln(cfg.stdout, "recovered verified baseline; no computation repeated")
	} else {
		_, err = fmt.Fprintf(cfg.stdout, "%s (%d -> %d Solution LOC, %d semantic passes)\n", receipt.Outcome, receipt.Tier1LOCBefore, receipt.Tier2LOCAfter, receipt.Tier2Passes)
	}
	if err != nil {
		return 2, err
	}
	return 0, nil
}
