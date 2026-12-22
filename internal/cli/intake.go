package cli

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"strings"

	"autoresearcher/internal/intake"
)

type repeatableStringFlag struct {
	values []string
}

func (f *repeatableStringFlag) String() string {
	return strings.Join(f.values, ",")
}

func (f *repeatableStringFlag) Set(val string) error {
	f.values = append(f.values, val)
	return nil
}

// researchIntakeExtractorHook is nil in production; unit tests in package cli
// may inject a deterministic offline PDFExtractor without mutating production code.
var researchIntakeExtractorHook intake.PDFExtractor

func cmdResearchIntake(ctx context.Context, args []string, cfg runConfig) (int, error) {
	fs := flag.NewFlagSet("research-intake", flag.ContinueOnError)
	fs.SetOutput(cfg.stderr)

	var (
		opts       intake.ResearchOptions
		queries    repeatableStringFlag
		localPDFs  repeatableStringFlag
		localIDs   repeatableStringFlag
		outputJSON bool
	)

	fs.StringVar(&opts.Topic, "topic", "", "local research topic description (never sent externally)")
	fs.Var(&queries, "query", "explicit public discovery query (repeatable; only queries are sent remotely)")
	fs.StringVar(&opts.RunDir, "run-dir", "", "target run; without --topic, enrich its existing 01_intake/problem.json")
	fs.StringVar(&opts.ProblemPath, "problem", "", "01_intake/problem.json (also infers --run-dir)")
	fs.StringVar(&opts.LocalDir, "local-pdfs", "", "directory of local PDFs, sorted after explicit --local-pdf inputs")
	fs.StringVar(&opts.ClearancePath, "novelty-clearance", "", "optional discovery hints (default: run's 02_novelty/novelty-clearance.json if present)")
	fs.StringVar(&opts.FixturesDir, "fixtures-dir", "", "offline replay of registry responses and URL-hashed PDFs")
	fs.BoolVar(&opts.Live, "live", false, "opt in to discovery using only problem.json public search terms and public PDF fetches")
	fs.BoolVar(&opts.OfflineLocalOnly, "offline", false, "forbid live requests (default in problem mode)")
	fs.StringVar(&opts.RepoRoot, "repo-root", "", "repository root containing research/v6/do_not_duplicate_2026_12.json")
	fs.StringVar(&opts.CredentialsEnv, "credentials-env", "", "external 0600 registry credentials file")
	fs.Var(&localPDFs, "local-pdf", "local PDF file path (repeatable; never sent externally)")
	fs.Var(&localIDs, "local-id", "optional canonical ID (doi:/arxiv:/mathnet:) paired 1:1 with all local PDFs")
	fs.IntVar(&opts.MaxPDFs, "max-pdfs", intake.DefaultMaxPDFs, "maximum total PDFs to ingest (1..20)")
	fs.IntVar(&opts.MaxPagesPerPDF, "max-pages-per-pdf", intake.DefaultMaxPagesPerPDF, "maximum physical pages per PDF (1..20)")
	fs.BoolVar(&opts.OfflineLocalOnly, "offline-local-only", false, "disable all remote HTTP requests and ingest local PDFs only")
	fs.BoolVar(&opts.Private, "private", false, "mark private_sources_used=true; defaults to local-only when --query is omitted")
	fs.BoolVar(&opts.WriteStarter, "write-starter", false, "create 01_intake/problem.json and 01_intake/Challenge.lean via O_EXCL when absent")
	fs.BoolVar(&outputJSON, "json", false, "print source manifest (or --topic draft dossier) as JSON")

	if err := validateFlagArgs(fs, args); err != nil {
		return 2, err
	}
	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0, nil
		}
		return 2, err
	}
	if fs.NArg() != 0 {
		return 2, fmt.Errorf("research-intake: unexpected positional arguments: %v", fs.Args())
	}

	opts.Queries = queries.values
	opts.LocalPDFs = localPDFs.values
	opts.LocalIDs = localIDs.values
	if opts.RepoRoot == "" && cfg.repoRoot != "" {
		opts.RepoRoot = cfg.repoRoot
	}
	opts.Transport = cfg.transport
	if researchIntakeExtractorHook != nil {
		opts.Extractor = researchIntakeExtractorHook
	}

	if opts.Topic == "" {
		return researchProblem(ctx, opts, cfg, outputJSON)
	}
	if opts.ProblemPath != "" || opts.LocalDir != "" || opts.ClearancePath != "" || opts.FixturesDir != "" || opts.Live {
		return 2, errors.New("research-intake: problem-mode flags conflict with --topic")
	}
	res, err := intake.Run(ctx, opts.Options)
	if err != nil {
		if outputJSON && res.Dossier.SchemaVersion != "" {
			_ = printJSON(cfg.stdout, res.Dossier)
		}
		if errors.Is(err, intake.ErrInput) {
			return 2, fmt.Errorf("research-intake: %w", err)
		}
		return 1, fmt.Errorf("research-intake: %w", err)
	}

	if outputJSON {
		if err := printJSON(cfg.stdout, res.Dossier); err != nil {
			return 1, err
		}
		return 0, nil
	}

	publicCount := 0
	for _, s := range res.Dossier.IngestedSources {
		if s.HasPublicCanonicalID {
			publicCount++
		}
	}
	fmt.Fprintf(cfg.stdout, "Stage 0 research intake complete: %d source(s) ingested (%d public canonical)\n", len(res.Dossier.IngestedSources), publicCount)
	fmt.Fprintf(cfg.stdout, "  Extracts:        %s\n", res.ExtractsPath)
	fmt.Fprintf(cfg.stdout, "  Dossier:         %s\n", res.DossierPath)
	fmt.Fprintf(cfg.stdout, "  Problem draft:   %s\n", res.ProblemDraftPath)
	fmt.Fprintf(cfg.stdout, "  Challenge draft: %s\n", res.ChallengeDraftPath)
	if res.StarterWritten {
		fmt.Fprintf(cfg.stdout, "  Starter files:   written (01_intake/problem.json, 01_intake/Challenge.lean)\n")
	}
	return 0, nil
}

func researchProblem(ctx context.Context, opts intake.ResearchOptions, cfg runConfig, asJSON bool) (int, error) {
	res, err := intake.Research(ctx, opts)
	if len(res.FailedRegistries) != 0 || res.FailedPDFs != 0 {
		fmt.Fprintf(cfg.stderr, "research-intake: failed registries %v; unavailable or unusable PDFs: %d\n", res.FailedRegistries, res.FailedPDFs)
	}
	if err != nil {
		code := 1
		if errors.Is(err, intake.ErrInput) {
			code = 2
		}
		return code, fmt.Errorf("research-intake: %w", err)
	}
	if asJSON {
		if err := printJSON(cfg.stdout, res.Manifest); err != nil {
			return 1, err
		}
	} else {
		fmt.Fprintf(cfg.stdout, "Stage 0: %d verified PDF(s); 01_intake/source_manifest.json and 01_intake/source_extracts.md (SHA-256 %s)\n", len(res.Manifest.Sources), res.Manifest.SourceExtractsSHA256)
	}
	return 0, nil
}
