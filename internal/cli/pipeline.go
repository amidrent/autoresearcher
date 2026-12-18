package cli

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"time"

	"autoresearcher/internal/pipeline"
)

func cmdPipelineCheck(ctx context.Context, args []string, cfg runConfig) (int, error) {
	var a admissionFlags
	var opts pipeline.CheckOptions
	fs := flag.NewFlagSet("pipeline-check", flag.ContinueOnError)
	fs.IntVar(&opts.ThroughStage, "through-stage", 7, "last stage to check (1..7)")
	fs.StringVar(&opts.ArchiveManifest, "archive-manifest", "", "owner-signed v3 manifest (historical audit only)")
	if err := a.parse(fs, args, cfg.stderr); err != nil {
		return 2, err
	}
	opts.RunDir, opts.PolicyPath = a.runDir, a.policy
	report, err := pipeline.Check(ctx, opts)
	code := 0
	if err != nil {
		code = 2
	}
	if a.json {
		err = errors.Join(err, admissionJSON(cfg.stdout, report))
	} else {
		fmt.Fprintf(cfg.stdout, "%s %s through stage %d\n", report.Status, report.Mode, report.ThroughStage)
	}
	return code, err
}

func cmdProofImport(ctx context.Context, args []string, cfg runConfig) (int, error) {
	var o pipeline.ImportOptions
	fs := flag.NewFlagSet("proof-import", flag.ContinueOnError)
	fs.SetOutput(cfg.stderr)
	fs.StringVar(&o.RunDir, "run-dir", "", "fresh admitted destination run")
	fs.StringVar(&o.SourceRunDir, "source-run-dir", "", "authenticated proof source")
	fs.StringVar(&o.TrustDir, "trust-dir", "", "external trust root with clearance-policy.json")
	fs.StringVar(&o.LegacyAttestation, "legacy-attestation", "", "owner-signed historical source attestation")
	fs.StringVar(&o.LeanRoot, "lean-root", "", "verification/lean directory")
	if err := validateFlagArgs(fs, args); err != nil {
		return 2, err
	}
	if err := fs.Parse(args); err != nil {
		return 2, err
	}
	if fs.NArg() != 0 || o.RunDir == "" || o.SourceRunDir == "" || o.TrustDir == "" {
		return 2, errors.New("proof-import requires --run-dir, --source-run-dir and --trust-dir without positional arguments")
	}
	meta, err := pipeline.ProofImport(ctx, o)
	if err != nil {
		return 2, fmt.Errorf("proof-import: %w", err)
	}
	return proofToolJSON(cfg.stdout, meta)
}

func cmdProofRun(ctx context.Context, args []string, cfg runConfig) (int, error) {
	var a admissionFlags
	var opts pipeline.ProofOptions
	fs := flag.NewFlagSet("proof-run", flag.ContinueOnError)
	fs.StringVar(&opts.TelemetryDB, "telemetry-db", "", "optional proof guard telemetry ledger")
	fs.StringVar(&opts.LeanRoot, "lean-root", "", "verification/lean directory")
	fs.StringVar(&opts.WorkerCmd, "worker-cmd", "", "test worker shell command (isolated process group)")
	fs.DurationVar(&opts.PollInterval, "poll-interval", 15*time.Second, "proof observation interval")
	if err := a.parse(fs, args, cfg.stderr); err != nil {
		return 2, err
	}
	opts.RunDir, opts.PolicyPath = a.runDir, a.policy
	meta, err := pipeline.ProofRun(ctx, opts)
	code := 0
	if errors.Is(err, pipeline.ErrGuardStop) {
		code = 3
	} else if err != nil {
		return 2, fmt.Errorf("proof-run: %w", err)
	}
	if a.json {
		err = errors.Join(err, admissionJSON(cfg.stdout, meta))
	} else {
		fmt.Fprintf(cfg.stdout, "%s (%d waves, %d min)\n", meta.Status, meta.WavesUsed, meta.WallMinutes)
	}
	return code, err
}
