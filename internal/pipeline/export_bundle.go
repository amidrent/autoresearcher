package pipeline

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
)

var ErrVerdictNotExportable = errors.New("run has no exportable sealed PC verdict")

// ExportBundle owns the bytes authenticated by the final round. Figure names
// are relative to the manuscript, never host paths or live run references.
type ExportBundle struct {
	RunID, EffectiveVerdict, DecisionSHA256 string
	FinalRound                              int
	BuildMetaSHA256, PaperTeXSHA256         string
	PaperTeX, ReferencesBib                 []byte
	Figures                                 map[string][]byte
}

// LoadVerifiedExportBundle always requires all seven stages, regardless of
// ThroughStage. An archival replay can replace freshness, never provenance.
func LoadVerifiedExportBundle(ctx context.Context, opts CheckOptions) (ExportBundle, error) {
	if err := ctx.Err(); err != nil {
		return ExportBundle{}, err
	}
	if opts.LegacyAttestation != "" {
		return ExportBundle{}, ErrVerdictNotExportable
	}
	root, err := openDir(opts.RunDir)
	if err != nil {
		return ExportBundle{}, fmt.Errorf("%w: %w", ErrVerdictNotExportable, err)
	}
	defer root.Close()
	// Archive, table and rebuttal checks use private temporary copies. Even
	// an ambient TMPDIR pointing back into the evidence must not mutate it.
	tmp, err := filepath.EvalSymlinks(os.TempDir())
	if err != nil {
		return ExportBundle{}, err
	}
	rel, err := filepath.Rel(root.Name(), tmp)
	if err != nil || filepath.IsLocal(rel) {
		return ExportBundle{}, errors.New("export requires an external temporary directory")
	}
	lease, err := proof.AcquireRunMutationReadOnly(root.Name())
	if err != nil {
		return ExportBundle{}, fmt.Errorf("%w: %w", ErrVerdictNotExportable, err)
	}
	defer lease.Close()
	r := &run{root: root, policyPath: opts.PolicyPath, lease: lease}
	if err := r.verifyExportStages(ctx, opts.ArchiveManifest); err != nil {
		return ExportBundle{}, fmt.Errorf("%w: %w", ErrVerdictNotExportable, err)
	}
	bundle, err := r.exportHistory(ctx)
	if err != nil {
		return ExportBundle{}, fmt.Errorf("%w: stage 7: %w", ErrVerdictNotExportable, err)
	}
	return bundle, nil
}

func (r *run) verifyExportStages(ctx context.Context, archive string) error {
	// Resolve the archival policy before validating historical model names,
	// exactly as for ordinary handoffs. Live clearance follows intake.
	if err := r.loadInputs(); err != nil {
		return fmt.Errorf("stage 1: %w", err)
	}
	if archive != "" {
		if err := r.clearance(ctx, archive); err != nil {
			return fmt.Errorf("stage 2: %w", err)
		}
	}
	if err := r.validateIntake(); err != nil {
		return fmt.Errorf("stage 1: %w", err)
	}
	if archive == "" {
		if err := r.clearance(ctx, ""); err != nil {
			return fmt.Errorf("stage 2: %w", err)
		}
	}
	stages := []func() error{
		func() error { return r.scorecard(true) },
		func() error {
			if _, err := inspect(r.root, provenancePath); err != nil {
				return errors.New("signed proof provenance required")
			}
			return r.proof()
		},
		r.checkAudit, r.paper,
	}
	for i, verify := range stages {
		if err := ctx.Err(); err != nil {
			return err
		}
		if err := verify(); err != nil {
			return fmt.Errorf("stage %d: %w", i+3, err)
		}
	}
	return nil
}

// Replay the sealed branch of referee/checkHistory with the same verifier
// primitives. Retain the authenticated decision and round objects instead of
// reopening a mutable decision mirror after the verifier returns.
func (r *run) exportHistory(ctx context.Context) (ExportBundle, error) {
	if r.sealed == nil {
		return ExportBundle{}, errors.New("missing sealed build")
	}
	h := &pcHistory{run: r, sessions: map[string]bool{}}
	n, err := series(r.root, refDir+"rounds", "", "r%d", 3)
	if err != nil || n != r.sealed.receipt.Round {
		return ExportBundle{}, errors.New("invalid final PC round")
	}
	if err := h.readDecisions(); err != nil {
		return ExportBundle{}, err
	}
	for i := 1; i <= n; i++ {
		if err := ctx.Err(); err != nil {
			return ExportBundle{}, err
		}
		q, err := h.startRound(i)
		if err != nil {
			return ExportBundle{}, err
		}
		if err := q.replay(); err != nil {
			return ExportBundle{}, err
		}
		if err := q.complete(); err != nil {
			return ExportBundle{}, err
		}
		h.previous = q
	}
	if h.next != len(h.decisions) || h.authorization != "" || h.previous.closedBy != "terminal" {
		return ExportBundle{}, errors.New("incomplete terminal history")
	}
	return h.previous.exportSnapshot(h.decisions[h.next-1])
}

func (q *roundReplay) exportVerdict(d signedDecision) (string, error) {
	verdict := d.value.Outcome
	if verdict == "FATAL_REJECT" {
		// Replay authenticated the terminal AW-01. Bind the exact bytes used
		// for TargetOutcome to that same eligibility and signature check.
		env, hash, err := readJSON[paper.OwnerOverrideEnvelope](q.root, ownerOverridePath)
		if err != nil {
			return "", err
		}
		verified, err := q.checkWaiver(q.build, d.value, q.evidence, d.hash, "")
		if err != nil || verified != hash {
			return "", errors.New("unverified or changed terminal owner override")
		}
		verdict = env.Override.TargetOutcome
	}
	if verdict != paper.ReadyForArXiv && verdict != paper.ArchiveOnly {
		return "", ErrVerdictNotExportable
	}
	return verdict, nil
}

func (q *roundReplay) exportSnapshot(d signedDecision) (ExportBundle, error) {
	verdict, err := q.exportVerdict(d)
	if err != nil {
		return ExportBundle{}, err
	}
	// startRound loaded tex and refs from the snapshot through pinned,
	// O_NOFOLLOW reads. The signed attempt, reviews and decision pin meta.
	s, b := q.build, q.bindingsV2
	live, err := document(q.root, texPath, maxSource)
	if err != nil || !bytes.Equal(live, s.tex) || digest(s.tex) != b.PaperTeXSHA256 ||
		digest(s.refs) != b.ReferencesBibSHA256 || d.value.BuildMetaSHA256 != b.BuildMetaSHA256 {
		return ExportBundle{}, errors.New("final manuscript binding mismatch")
	}
	if _, err := screenTeX(uncomment(string(s.tex))); err != nil {
		return ExportBundle{}, err
	}
	figures := make(map[string][]byte, len(s.meta.FigureInputs))
	for _, f := range s.meta.FigureInputs {
		name := strings.TrimPrefix(f.Path, "06_paper/")
		if !vectorPath.MatchString(name) || s.files[name] != f.SHA256 {
			return ExportBundle{}, errUnsafe
		}
		raw, err := document(q.root, roundDir(b.Round)+"snapshot/"+name, maxSource)
		if err != nil || digest(raw) != f.SHA256 {
			return ExportBundle{}, errors.New("final figure binding mismatch")
		}
		figures[name] = raw
	}
	return ExportBundle{
		RunID: b.RunID, EffectiveVerdict: verdict, DecisionSHA256: d.hash, FinalRound: b.Round,
		BuildMetaSHA256: b.BuildMetaSHA256, PaperTeXSHA256: b.PaperTeXSHA256,
		PaperTeX: s.tex, ReferencesBib: s.refs, Figures: figures,
	}, nil
}
