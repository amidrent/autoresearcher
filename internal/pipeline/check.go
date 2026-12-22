package pipeline

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

type CheckOptions struct {
	RunDir, PolicyPath, ArchiveManifest, LegacyAttestation string
	ThroughStage                                           int
}

// A check is evidence about existing artifacts, not a launch capability.
type Report struct {
	Mode         string `json:"mode"`
	Status       string `json:"status"`
	ThroughStage int    `json:"through_stage"`
	FailedStage  int    `json:"failed_stage,omitzero"`
}

func (out Report) failed(stage int, err error) (Report, error) {
	out.FailedStage = stage
	return out, fmt.Errorf("stage %d: %w", stage, err)
}

type run struct {
	root              *os.Root
	policyPath        string
	policy            novelty.Policy // active root, never replaced by historical evidence
	archival          bool           // set only by successful owner-authorized Stage 2 replay
	archivalPolicy    novelty.Policy
	legacyAttestation string
	lease             *proof.RunMutation
	boundAuditHash    string
	boundSourcesHash  string
	problem           admission.Problem
	challenge         []byte
	meta              RunMeta
	decls             map[string]bool
	bindings          Bindings
	receipt           verifier.Receipt
	profile           paper.ProofProfile
	spans             map[string]paper.LeanDecl
	sealed            *sealedPaper
	bindingsV2        paper.ReviewBindingsV2
}

func Check(ctx context.Context, opts CheckOptions) (Report, error) {
	out := Report{Mode: "live", Status: "FAIL", ThroughStage: opts.ThroughStage}
	if opts.ArchiveManifest != "" {
		out.Mode = "archival"
	} else if opts.LegacyAttestation != "" {
		return out, errors.New("--legacy-attestation requires --archive-manifest")
	}
	if opts.ThroughStage < 1 || opts.ThroughStage > 7 {
		return out, errors.New("--through-stage must be 1..7")
	}
	root, err := openDir(opts.RunDir)
	if err != nil {
		return out, err
	}
	defer root.Close()
	r := &run{root: root, policyPath: opts.PolicyPath, legacyAttestation: opts.LegacyAttestation}
	// Pin one complete generation across every downstream handoff, not just
	// the signature check. Immutable archives need not contain a lock inode.
	defer func() {
		if r.lease != nil {
			r.lease.Close()
		}
	}()
	if err := ctx.Err(); err != nil {
		return out, err
	}
	if err := r.loadInputs(); err != nil {
		return out.failed(1, err)
	}
	// Historical model names can be checked only after owner membership and
	// the signed Stage 2 bundle have identified the exact policy for this run.
	if opts.ArchiveManifest != "" {
		if err := r.clearance(ctx, opts.ArchiveManifest); err != nil {
			return out.failed(2, err)
		}
	}
	if err := r.validateIntake(); err != nil {
		return out.failed(1, err)
	}
	if opts.ArchiveManifest == "" && opts.ThroughStage >= 2 {
		if err := r.clearance(ctx, ""); err != nil {
			return out.failed(2, err)
		}
	}
	checks := [...]func() error{
		3: func() error { return r.scorecard(opts.ThroughStage >= 4) },
		4: func() error {
			r.lease, err = proof.AcquireRunMutationShared(root.Name())
			if err != nil {
				return err
			}
			return r.proof()
		},
		5: r.checkAudit,
		6: r.paper,
		7: r.referee,
	}
	for stage := 3; stage <= opts.ThroughStage; stage++ {
		if err := ctx.Err(); err != nil {
			return out, err
		}
		if err := checks[stage](); err != nil {
			return out.failed(stage, err)
		}
	}
	out.Status = "PASS"
	return out, nil
}

// Decode and hash one and the same bounded descriptor snapshot. Signatures
// authenticate canonical objects; links between files pin their original bytes.
func readJSON[T any](root *os.Root, name string) (T, string, error) {
	var v T
	raw, err := document(root, name, maxDocument)
	if err != nil || novelty.Decode(raw, &v) != nil {
		return v, "", fmt.Errorf("missing or invalid %s", name)
	}
	return v, digest(raw), nil
}

// Only evidence checks may consult this policy. Live launch paths always use
// r.policy, including freshClearance on a previously inspected archive.
func (r *run) evidencePolicy() novelty.Policy {
	if r.archival {
		return r.archivalPolicy
	}
	return r.policy
}

func (r *run) intake() error {
	if err := r.loadInputs(); err != nil {
		return err
	}
	return r.validateIntake()
}

func (r *run) loadInputs() error {
	st, err := os.Lstat(r.policyPath)
	if err != nil || !regular(st) {
		return errors.New("unsafe clearance policy")
	}
	policy, err := admission.LoadExternalPolicy(r.root.Name(), r.policyPath)
	if err != nil {
		return err
	}
	p, err := admission.LoadProblem(r.root.Name())
	if err != nil {
		return err
	}
	challenge, err := document(r.root, admission.ChallengePath, maxSource)
	if err != nil || digest(challenge) != p.ChallengeSHA256 {
		return errors.New("challenge changed during intake")
	}
	r.policy, r.problem, r.challenge, r.archival = policy, p, challenge, false
	return nil
}

func (r *run) validateIntake() error {
	p, err := admission.ValidateIntakeWithPolicy(r.root.Name(), r.evidencePolicy())
	if err != nil || !reflect.DeepEqual(p, r.problem) {
		return errors.New("invalid or changed intake")
	}
	return nil
}

// RequireClearance is the public entry point for novelty's v3 archiveMember.
// Accept only its signed-envelope branch, never a bare policy-pinned manifest.
func (r *run) archive(ctx context.Context, path string) error {
	parent, err := openDir(filepath.Dir(path))
	if err != nil {
		return err
	}
	defer parent.Close()
	data, err := read(parent, filepath.Base(path), 8<<20)
	var envelope novelty.ArchiveEnvelope
	if err != nil || novelty.Decode(data, &envelope) != nil {
		return errors.New("signed archive envelope required")
	}
	return scratch(func(dir string) error {
		manifest, challenge := filepath.Join(dir, "archive.json"), filepath.Join(dir, "Challenge.lean")
		if err := os.WriteFile(manifest, data, 0600); err != nil {
			return err
		}
		if err := os.WriteFile(challenge, r.challenge, 0600); err != nil {
			return err
		}
		// RequireClearance takes a path. Use the pinned active owner, not a
		// second read of a possibly rotated external policy.
		policy := filepath.Join(dir, "policy.json")
		raw, err := novelty.Canonical(r.policy)
		if err != nil {
			return err
		}
		if err := os.WriteFile(policy, raw, 0600); err != nil {
			return err
		}
		p := r.problem
		auth, err := novelty.RequireClearance(ctx, novelty.Request{
			Config: novelty.Config{PolicyPath: policy, Domain: p.DomainProfile, ReplayArchive: true, ArchiveManifest: manifest},
			Path:   challenge, Track: p.Track, Kind: novelty.Lean, TargetDecl: p.TargetDecl, VerifyOnly: true,
		})
		if err != nil || !auth.Archive() || auth.Snapshot().Digest() != p.ChallengeSHA256 {
			return errors.New("unauthenticated archival membership")
		}
		return nil
	})
}

func (r *run) boundBundle() (novelty.ClearanceBundle, error) {
	var b novelty.ClearanceBundle
	raw, err := document(r.root, admission.ClearancePath, maxSource)
	if err != nil || novelty.Decode(raw, &b) != nil {
		return b, errors.New("invalid novelty clearance")
	}
	m, err := r.problem.ToCandidateManifest()
	if err != nil || !reflect.DeepEqual(b.Manifest, m) {
		return b, errors.New("clearance does not bind this problem")
	}
	return b, nil
}

func (r *run) clearance(ctx context.Context, archive string) error {
	if archive != "" {
		if err := r.archive(ctx, archive); err != nil {
			return err
		}
	}
	b, err := r.boundBundle()
	if err != nil {
		return err
	}
	var effPolicy novelty.Policy
	if archive == "" {
		err = novelty.VerifyClearance(b, r.policy, r.problem.ProverFamily, time.Now())
	} else {
		effPolicy, err = r.policy.ResolveArchivalPolicy(b)
		if err != nil {
			return err
		}
		err = novelty.VerifyClearanceArchival(b, effPolicy, r.problem.ProverFamily)
	}
	if err != nil {
		return err
	}
	if v, err := novelty.Layer1Challenge(b.Manifest, "", r.challenge); err != nil || v.Verdict != novelty.Pass {
		return errors.New("challenge blocked by local Layer 1")
	}
	r.archival, r.archivalPolicy = archive != "", effPolicy
	return nil
}

func (r *run) scorecard(requireAdmission bool) error {
	evaluate := admission.EvaluateWithPolicy
	if r.archival {
		evaluate = admission.EvaluateArchivalWithPolicy
	}
	card, err := evaluate(r.root.Name(), r.evidencePolicy())
	if err != nil {
		return err
	}
	if !card.NoveltyClearance {
		return errors.New("invalid or expired novelty clearance")
	}
	problem, err := novelty.Canonical(r.problem)
	if err != nil || digest(problem) != card.ProblemSHA256 || card.HardFail {
		return errors.New("failed or inconsistent admission evidence")
	}
	if err := admission.CheckScorecard(r.root.Name(), card); err != nil {
		return err
	}
	if requireAdmission && !card.Admitted() {
		return errors.New("proof requires positive admission")
	}
	r.boundSourcesHash = card.SourceExtractsSHA256
	return nil
}
