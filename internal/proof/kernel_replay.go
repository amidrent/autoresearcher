package proof

import (
	"context"
	"encoding/json"
	"fmt"
	"maps"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

const (
	KernelReplayReceiptSchema  = "ar.kernel_replay_receipt.v1"
	KernelReplayEnvelopeSchema = "ar.kernel_replay_envelope.v1"
)

type KernelReplayReceipt struct {
	SchemaVersion string `json:"schema_version"`
	StatementRef
	LeanStatement      string            `json:"lean_statement"`
	ChallengeSource    string            `json:"challenge_source"`
	ExpectedTypeSource string            `json:"expected_type_source"`
	SolutionSource     string            `json:"solution_source"`
	ExpectedTypeSHA256 string            `json:"expected_type_sha256"`
	SourceSHA256       string            `json:"source_sha256"`
	Witness            map[string]string `json:"witness"`
	VerifierReceipt    verifier.Receipt  `json:"verifier_receipt"`
}

type KernelReplayEnvelope struct {
	SchemaVersion string              `json:"schema_version"`
	Receipt       KernelReplayReceipt `json:"receipt"`
	Signature     []byte              `json:"signature"`
}

// Derive the full import list solely from the retranslated statement. In
// particular the signed expected stub cannot choose extra notation or tactics.
func CanonicalReplayImports(ir SubLemmaIR) []string {
	imports := []string{"Init"}
	real, sqrt := false, false
	var visit func(*IRTerm)
	visit = func(t *IRTerm) {
		real = real || t.Sort == "Real"
		sqrt = sqrt || t.Op == "sqrt"
		for _, a := range t.Args {
			visit(a)
		}
	}
	visit(ir.Conclusion)
	for _, a := range ir.Assumptions {
		visit(a)
	}
	for _, v := range ir.Variables {
		switch v.Sort {
		case "PiVec":
			imports = append(imports, "Mathlib.Analysis.Normed.Group.Constructions", "Mathlib.Analysis.Normed.Group.Real", "Mathlib.Algebra.BigOperators.Fin")
			real = true
		case "EuclidVec":
			imports = append(imports, "Mathlib.Analysis.InnerProductSpace.PiL2")
			real = true
		case "Mat":
			imports = append(imports, "Mathlib.LinearAlgebra.Matrix.PosDef", "Mathlib.LinearAlgebra.Matrix.Trace")
			real = true
		case "Real":
			real = true
		case "Nat", "Int":
			imports = append(imports, "Mathlib.Data."+v.Sort+".Notation")
		}
	}
	if real {
		imports = append(imports, "Mathlib.Basic.Real.Basic", "Mathlib.Tactic.NormNum")
	}
	if sqrt {
		imports = append(imports, "Mathlib.Analysis.Real.Sqrt", "Mathlib.Tactic.NormNum.RealSqrt")
	}
	slices.Sort(imports)
	return slices.Compact(imports)
}
func replayHeader(imports []string) string {
	return "import " + strings.Join(imports, "\nimport ") + "\n\n"
}
func CanonicalExpectedModule(imports []string, statement string) string {
	return replayHeader(imports) + "def V6Expected : Prop := ¬ (" + statement + ")\n"
}
func (r KernelReplayReceipt) Validate() error {
	v := r.VerifierReceipt
	if r.SchemaVersion != KernelReplayReceiptSchema || !r.valid() || digest([]byte(r.LeanStatement)) != r.LeanStatementSHA256 || len(r.ExpectedTypeSource) > 64<<10 || len(r.SolutionSource) == 0 || len(r.SolutionSource) > 64<<10 {
		return ErrInvalid
	}
	ir, err := TranslateLeanStatement(r.LeanStatement)
	if err != nil || !ir.IsHardPrunable() || r.Witness == nil || !witnessTypedV2(ir, r.Witness) || r.ExpectedTypeSource != CanonicalExpectedModule(CanonicalReplayImports(ir), r.LeanStatement) {
		return ErrInvalid
	}
	if digest([]byte(r.ExpectedTypeSource)) != r.ExpectedTypeSHA256 || v.ExpectedTypeSHA256 != r.ExpectedTypeSHA256 || digest([]byte(r.SolutionSource)) != r.SourceSHA256 || len(v.SolutionFiles) != 1 || v.SolutionFiles[0].SHA256 != r.SourceSHA256 || r.ChallengeSource != verifier.RefutationChallenge || digest([]byte(r.ChallengeSource)) != v.ChallengeSHA256 {
		return ErrInvalid
	}
	if v.TargetDecl != "Solution.Vault.ar_refute_"+r.LeanStatementSHA256[:8]+".refutation" || v.Status != "verified" || !v.ComparatorPass || !v.LeancheckerPass || !v.SandboxEnforced || v.SorryCount != 0 || !standardAxioms(v.Axioms) {
		return ErrInvalid
	}
	return nil
}
func (r KernelReplayReceipt) SHA256() string {
	raw, err := novelty.Canonical(r)
	if err != nil {
		return ""
	}
	return digest(raw)
}
func (e KernelReplayEnvelope) VerifyForScreen(policy novelty.Policy, s SubLemmaScreenRecord) error {
	r := e.Receipt
	if s.Validate() != nil || s.SchemaVersion != SubLemmaScreenSchema || s.Verdict != "falsified" || e.SchemaVersion != KernelReplayEnvelopeSchema || r.Validate() != nil || !novelty.VerifyV3(policy, novelty.V4KernelReplay, r, e.Signature) || r.SHA256() != s.KernelReplaySHA256 || s.StatementRef != r.StatementRef || !maps.Equal(s.Witness, r.Witness) {
		return ErrInvalid
	}
	ir, _ := TranslateLeanStatement(r.LeanStatement)
	if ir.SHA256() != s.IRSHA256 {
		return ErrInvalid
	}
	return nil
}
func replayPath(s SubLemmaScreenRecord) string {
	return "replay_receipts/" + s.KernelReplaySHA256 + ".json"
}
func publishReplay(d *PinnedDir, a Authority, r KernelReplayReceipt, s SubLemmaScreenRecord) error {
	if r.Validate() != nil {
		return ErrInvalid
	}
	sig, err := novelty.SignV3(a.TrustDir, a.Policy, novelty.V4KernelReplay, r)
	if err != nil {
		return err
	}
	e := KernelReplayEnvelope{KernelReplayEnvelopeSchema, r, sig}
	if err := e.VerifyForScreen(a.Policy, s); err != nil {
		return err
	}
	data, err := novelty.Canonical(e)
	if err != nil {
		return err
	}
	if err = d.WriteAtomic(replayPath(s), data); err != nil {
		return err
	}
	return d.dir.Sync()
}
func verifyReplay(d *PinnedDir, p novelty.Policy, s SubLemmaScreenRecord) error {
	if !hashes(s.KernelReplaySHA256) {
		return ErrInvalid
	}
	raw, err := d.ReadFile(replayPath(s), toolLimit)
	if err != nil {
		return err
	}
	var e KernelReplayEnvelope
	if err = novelty.Decode(raw, &e); err != nil {
		return err
	}
	return e.VerifyForScreen(p, s)
}
func VerifyScreenReplay(root string, p novelty.Policy, s SubLemmaScreenRecord) error {
	d, err := openStage(root, false)
	if err != nil {
		return err
	}
	defer d.Close()
	return verifyReplay(d, p, s)
}

// Only called after witnessTypedV2: no user or solver expressions are spliced
// into the proof. Specialization leaves all hypotheses as obligations.
func leanValue(v IRVariable, raw string) string {
	switch v.Sort {
	case "PiVec", "EuclidVec":
		var a []string
		_ = json.Unmarshal([]byte(raw), &a)
		lit := "![" + strings.Join(a, ", ") + "]"
		if v.Sort == "EuclidVec" {
			return "(WithLp.toLp 2 " + lit + ")"
		}
		return lit
	case "Mat":
		var m [][]string
		_ = json.Unmarshal([]byte(raw), &m)
		rows := make([]string, len(m))
		for i, row := range m {
			rows[i] = strings.Join(row, ", ")
		}
		return "!![" + strings.Join(rows, "; ") + "]"
	}
	return "(" + raw + ")"
}

// The canonical IR separates variables from assumptions. Recover only the
// explicit outer binder order from the already translated Lean bytes; arrows
// after the binder prefix remain implications in the specialized conclusion.
func replayArguments(statement string, w map[string]string, tactic string) string {
	p := newArithmetic(statement, nil)
	tokens := p.tokens
	p.binders()
	p.tokens = tokens[:len(tokens)-len(p.tokens)]
	var args strings.Builder
	for p.take("∀") {
		for {
			grouped := p.take("(")
			for !p.take(":") {
				name := p.pop()
				typ := p.names[name]
				if typ.sort == "Prop" {
					args.WriteString(" (by " + strings.ReplaceAll(tactic, "\n  ", "; ") + ")")
				} else {
					args.WriteString(" " + leanValue(IRVariable{name, typ.sort, typ.m, typ.n}, w[name]))
				}
			}
			if !grouped {
				p.annotation()
			} else {
				// Skip the whole type, including nested quantifiers and groups.
				for depth := 1; depth > 0; {
					switch p.pop() {
					case "(":
						depth++
					case ")":
						depth--
					}
				}
			}
			if p.take(",") {
				break
			}
		}
	}
	return args.String()
}

func replaySources(s SubLemmaCheckSpec, ir SubLemmaIR, w map[string]string) verifier.RefutationOptions {
	slug := "ar_refute_" + s.LeanStatementSHA256[:8]
	decl := "Solution.Vault." + slug + ".refutation"
	imports := CanonicalReplayImports(ir)
	var tactic string
	switch {
	case slices.Contains(imports, "Mathlib.Analysis.InnerProductSpace.PiL2"):
		tactic = "try simp only [EuclideanSpace.norm_eq, Real.sqrt_le_iff]\n  norm_num [Fin.sum_univ_succ, Fin.forall_fin_succ, Real.norm_eq_abs]"
	case slices.Contains(imports, "Mathlib.Analysis.Normed.Group.Constructions"):
		tactic = "norm_num [pi_norm_le_iff_of_nonempty, Fin.sum_univ_succ, Fin.forall_fin_succ, Real.norm_eq_abs]"
	case slices.Contains(imports, "Mathlib.Tactic.NormNum"):
		tactic = "norm_num"
	default:
		tactic = "decide"
	}
	proof := "intro h\n  have bad := h" + replayArguments(s.LeanStatement, w, tactic) + "\n  revert bad\n  " + tactic
	source := fmt.Sprintf("%stheorem %s : ¬ (%s) := by\n  %s\n", replayHeader(imports), decl, s.LeanStatement, proof)
	return verifier.RefutationOptions{Slug: slug, Decl: decl, StatementSHA256: s.LeanStatementSHA256, ExpectedType: []byte(CanonicalExpectedModule(imports, s.LeanStatement)), Source: []byte(source), MaxCPUSeconds: 30, MaxASBytes: 32 << 30}
}
func (f Falsifier) replay(ctx context.Context, s SubLemmaCheckSpec, ir SubLemmaIR, w map[string]string) (*KernelReplayReceipt, error) {
	if !ir.IsHardPrunable() || w == nil || !witnessTypedV2(ir, w) {
		return nil, ErrInvalid
	}
	if f.Budget != nil {
		lease, err := f.Budget.AcquireBatch(ctx)
		if err != nil {
			return nil, err
		}
		defer lease.Close()
	}
	_, runtime, err := f.Runtime.roots()
	if err != nil {
		return nil, err
	}
	o := replaySources(s, ir, w)
	o.LeanRoot = filepath.Join(runtime, "verification/lean")
	deadline, _ := ctx.Deadline()
	o.Timeout = time.Until(deadline)
	if o.Timeout <= 0 {
		return nil, context.DeadlineExceeded
	}
	v, err := verifier.VerifyRefutation(ctx, o)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", v.FailureDetail, err)
	}
	r := &KernelReplayReceipt{SchemaVersion: KernelReplayReceiptSchema, StatementRef: s.StatementRef, LeanStatement: s.LeanStatement, ChallengeSource: verifier.RefutationChallenge, ExpectedTypeSource: string(o.ExpectedType), SolutionSource: string(o.Source), ExpectedTypeSHA256: digest(o.ExpectedType), SourceSHA256: digest(o.Source), Witness: w, VerifierReceipt: v}
	return r, r.Validate()
}
