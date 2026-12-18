package cli

import (
	"context"
	"errors"
	"flag"
	"fmt"

	"autoresearcher/internal/proof"
)

func cmdMidproofLookup(ctx context.Context, args []string, cfg runConfig) (int, error) {
	var a admissionFlags
	var r proof.Retriever
	var q proof.MidproofQuery
	flags := flag.NewFlagSet("midproof-lookup", flag.ContinueOnError)
	flags.StringVar(&r.StrategistTokenFile, "strategist-token-file", "", "active controller-issued 0600 Strategist token file")
	flags.StringVar(&r.CredentialsEnv, "credentials-env", "", "external 0600 registry credentials (required for keyed sources)")
	flags.IntVar(&r.MaxQueries, "max-queries", 12, "run quota (1..12; cannot increase an existing quota)")
	flags.StringVar(&q.Source, "source", "", "loogle_mathlib4, arxiv_api, openalex_works, github_code or formal_conjectures")
	flags.StringVar(&q.Query, "query", "", "public search terms or Mathlib pattern")
	flags.StringVar(&q.BranchID, "branch-id", "b01", "controller-assigned portfolio branch")
	flags.IntVar(&q.TopK, "top-k", 5, "maximum first-page hits (1..15)")
	if err := a.parse(flags, args, cfg.stderr); err != nil {
		return 2, err
	}
	if r.StrategistTokenFile == "" || q.Query == "" || q.Source == "" {
		return 2, errors.New("midproof-lookup requires --strategist-token-file, --source and --query")
	}
	// Lookup replays live admission and the persisted scorecard before any
	// writes and again after waiting for a provider slot. No archive mode.
	r.RunDir, r.PolicyPath, r.Transport = a.runDir, a.policy, cfg.transport
	refs, err := r.Lookup(ctx, q)
	if err != nil {
		return 2, fmt.Errorf("midproof-lookup: %w", err)
	}
	if a.json {
		err = admissionJSON(cfg.stdout, refs)
	} else {
		_, err = fmt.Fprintf(cfg.stdout, "%s: %d hits in 04_proof/retrieved_refs/%s.json\n", refs.QueryID, len(refs.Hits), refs.QueryID)
	}
	if err != nil {
		return 2, err
	}
	return 0, nil
}
