package proof

import (
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
	"context"
	"errors"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

const typedStatement = "∀ (x₁ : ℝ) (y : ℤ), 0 ≤ x₁ → y ≠ 0 → ¬ (√x₁ < |x₁|) ∧ max y 0 ≥ min 0 y"
const typedDigest = "2d6f5a58c8b84a96c1005b66b928760d026c4eab0a96b8bd7921a0157c5d87c5"

// Shared with engine/tests/test_sublemma_falsifier.py. Frozen TSV columns:
// case, exact Lean statement, SHA-256, canonical UTF-8 JSON (not generated at test time).
const wireGoldens = `
F1	∀ n : ℕ, n > 2 → n * n < 2 * n + 3	0033df3dc06ef320109e2b508bab9543deeacf6a41480eb945595dd818ab7276	{"assumptions":[{"args":[{"op":"var","sort":"Nat","value":"n"},{"op":"num","sort":"Nat","value":"2"}],"op":">","sort":"Prop"}],"conclusion":{"args":[{"args":[{"op":"var","sort":"Nat","value":"n"},{"op":"var","sort":"Nat","value":"n"}],"op":"*","sort":"Nat"},{"args":[{"args":[{"op":"num","sort":"Nat","value":"2"},{"op":"var","sort":"Nat","value":"n"}],"op":"*","sort":"Nat"},{"op":"num","sort":"Nat","value":"3"}],"op":"+","sort":"Nat"}],"op":"<","sort":"Prop"},"schema_version":"ar.sublemma_ir.v1","variables":[{"name":"n","sort":"Nat"}]}
F2	∀ n : ℕ, n = 0	a9c7194c68f729becd16f574332d60c73524cc5cf93b4e530941be44a21e4255	{"assumptions":[],"conclusion":{"args":[{"op":"var","sort":"Nat","value":"n"},{"op":"num","sort":"Nat","value":"0"}],"op":"=","sort":"Prop"},"schema_version":"ar.sublemma_ir.v1","variables":[{"name":"n","sort":"Nat"}]}
F3	∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef → 0 ≤ A 0 1	d0861b421e99ac947874c055572da481139b08ebc2ad6846ab69d7d6bfb9a4d0	{"assumptions":[{"args":[{"op":"var","sort":"Mat","value":"A"}],"op":"pos_semidef","sort":"Prop"}],"conclusion":{"args":[{"op":"num","sort":"Real","value":"0"},{"args":[{"op":"var","sort":"Mat","value":"A"},{"op":"num","sort":"Fin","value":"0"},{"op":"num","sort":"Fin","value":"1"}],"op":"mat_get","sort":"Real"}],"op":"≤","sort":"Prop"},"domain_tags":["matrix","psd"],"hard_prunable":true,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"2","dim_n":"2","name":"A","sort":"Mat"}]}
F4	∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 → x 0 + x 1 ≤ 1	72b3d852cabb0fac79b9cb1d18fe687d72b4afeced85e1850493098484e96ec7	{"assumptions":[{"args":[{"args":[{"op":"var","sort":"EuclidVec","value":"x"}],"op":"euclid_norm","sort":"Real"},{"op":"num","sort":"Real","value":"1"}],"op":"≤","sort":"Prop"}],"conclusion":{"args":[{"args":[{"args":[{"op":"var","sort":"EuclidVec","value":"x"},{"op":"num","sort":"Fin","value":"0"}],"op":"vec_get","sort":"Real"},{"args":[{"op":"var","sort":"EuclidVec","value":"x"},{"op":"num","sort":"Fin","value":"1"}],"op":"vec_get","sort":"Real"}],"op":"+","sort":"Real"},{"op":"num","sort":"Real","value":"1"}],"op":"≤","sort":"Prop"},"domain_tags":["soc","vector"],"hard_prunable":true,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"2","name":"x","sort":"EuclidVec"}]}
F5	∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → (∑ i, (x i) ^ 2) ≥ 1 / 2	de4b83ba75ffe780f43296ded5c7a9db5aaa9f2baa42a03c59297f210d877de0	{"assumptions":[{"args":[{"args":[{"op":"num","sort":"Real","value":"0"},{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"var","sort":"Fin","value":"i"}],"op":"vec_get","sort":"Real"}],"op":"≤","sort":"Prop"}],"op":"fin_forall","sort":"Prop","value":"i:Fin:3"},{"args":[{"args":[{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"var","sort":"Fin","value":"i"}],"op":"vec_get","sort":"Real"}],"op":"fin_sum","sort":"Real","value":"i:Fin:3"},{"op":"num","sort":"Real","value":"1"}],"op":"=","sort":"Prop"}],"conclusion":{"args":[{"args":[{"args":[{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"var","sort":"Fin","value":"i"}],"op":"vec_get","sort":"Real"},{"op":"num","sort":"Nat","value":"2"}],"op":"^","sort":"Real"}],"op":"fin_sum","sort":"Real","value":"i:Fin:3"},{"args":[{"op":"num","sort":"Real","value":"1"},{"op":"num","sort":"Real","value":"2"}],"op":"/","sort":"Real"}],"op":"≥","sort":"Prop"},"domain_tags":["polyhedral","vector"],"hard_prunable":true,"quantifier_class":"bounded_forall","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"3","name":"x","sort":"PiVec"}]}
D1	∀ x : Fin 3 → ℝ, (∀ i, 1 ≤ x i) → (∑ i, x i) = 1 → x 0 ≤ 0	40728b515185772a7a6c16e5823a35158c1e0eaebf3bdaa764fc150d6aa2e7a7	{"assumptions":[{"args":[{"args":[{"op":"num","sort":"Real","value":"1"},{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"var","sort":"Fin","value":"i"}],"op":"vec_get","sort":"Real"}],"op":"≤","sort":"Prop"}],"op":"fin_forall","sort":"Prop","value":"i:Fin:3"},{"args":[{"args":[{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"var","sort":"Fin","value":"i"}],"op":"vec_get","sort":"Real"}],"op":"fin_sum","sort":"Real","value":"i:Fin:3"},{"op":"num","sort":"Real","value":"1"}],"op":"=","sort":"Prop"}],"conclusion":{"args":[{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"num","sort":"Fin","value":"0"}],"op":"vec_get","sort":"Real"},{"op":"num","sort":"Real","value":"0"}],"op":"≤","sort":"Prop"},"domain_tags":["polyhedral","vector"],"hard_prunable":true,"quantifier_class":"bounded_forall","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"3","name":"x","sort":"PiVec"}]}
D4	∀ u : Fin 2 → ℝ, (∀ i, -1 ≤ u i ∧ u i ≤ 1) → ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ y + u 0 ≤ 1 / 2 ∧ y - u 0 ≥ 1 / 2	12b946a15c4721f85eae2d464c65ec8f4ba566fcb330e2baff243627ac307fe3	{"assumptions":[{"args":[{"args":[{"args":[{"args":[{"op":"num","sort":"Real","value":"1"}],"op":"neg","sort":"Real"},{"args":[{"op":"var","sort":"PiVec","value":"u"},{"op":"var","sort":"Fin","value":"i"}],"op":"vec_get","sort":"Real"}],"op":"≤","sort":"Prop"},{"args":[{"args":[{"op":"var","sort":"PiVec","value":"u"},{"op":"var","sort":"Fin","value":"i"}],"op":"vec_get","sort":"Real"},{"op":"num","sort":"Real","value":"1"}],"op":"≤","sort":"Prop"}],"op":"∧","sort":"Prop"}],"op":"fin_forall","sort":"Prop","value":"i:Fin:2"}],"conclusion":{"args":[{"args":[{"args":[{"op":"num","sort":"Real","value":"0"},{"op":"var","sort":"Real","value":"y"}],"op":"≤","sort":"Prop"},{"args":[{"args":[{"op":"var","sort":"Real","value":"y"},{"op":"num","sort":"Real","value":"1"}],"op":"≤","sort":"Prop"},{"args":[{"args":[{"args":[{"op":"var","sort":"Real","value":"y"},{"args":[{"op":"var","sort":"PiVec","value":"u"},{"op":"num","sort":"Fin","value":"0"}],"op":"vec_get","sort":"Real"}],"op":"+","sort":"Real"},{"args":[{"op":"num","sort":"Real","value":"1"},{"op":"num","sort":"Real","value":"2"}],"op":"/","sort":"Real"}],"op":"≤","sort":"Prop"},{"args":[{"args":[{"op":"var","sort":"Real","value":"y"},{"args":[{"op":"var","sort":"PiVec","value":"u"},{"op":"num","sort":"Fin","value":"0"}],"op":"vec_get","sort":"Real"}],"op":"-","sort":"Real"},{"args":[{"op":"num","sort":"Real","value":"1"},{"op":"num","sort":"Real","value":"2"}],"op":"/","sort":"Real"}],"op":"≥","sort":"Prop"}],"op":"∧","sort":"Prop"}],"op":"∧","sort":"Prop"}],"op":"∧","sort":"Prop"}],"op":"exists","sort":"Prop","value":"y:Real"},"domain_tags":["polyhedral","recourse","vector"],"hard_prunable":false,"quantifier_class":"forall_exists","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"2","name":"u","sort":"PiVec"}]}
Pi	∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → x 0 + x 1 ≤ 1	a4f40512cb6df7c034d67ee7cc97a11d44f86dd469b1de2a540cc81deb017d0a	{"assumptions":[{"args":[{"args":[{"op":"var","sort":"PiVec","value":"x"}],"op":"pi_norm","sort":"Real"},{"op":"num","sort":"Real","value":"1"}],"op":"≤","sort":"Prop"}],"conclusion":{"args":[{"args":[{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"num","sort":"Fin","value":"0"}],"op":"vec_get","sort":"Real"},{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"num","sort":"Fin","value":"1"}],"op":"vec_get","sort":"Real"}],"op":"+","sort":"Real"},{"op":"num","sort":"Real","value":"1"}],"op":"≤","sort":"Prop"},"domain_tags":["vector"],"hard_prunable":true,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"2","name":"x","sort":"PiVec"}]}
Nested	∀ (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), (∑ i, ∑ j, A i j) = 1	199f0ec6b7b9d698358c6de82a0f10a7f0f3b2a26abf952cdca3cda358763530	{"assumptions":[],"conclusion":{"args":[{"args":[{"args":[{"args":[{"op":"var","sort":"Mat","value":"A"},{"op":"var","sort":"Fin","value":"i"},{"op":"var","sort":"Fin","value":"j"}],"op":"mat_get","sort":"Real"}],"op":"fin_sum","sort":"Real","value":"j:Fin:n"}],"op":"fin_sum","sort":"Real","value":"i:Fin:m"},{"op":"num","sort":"Real","value":"1"}],"op":"=","sort":"Prop"},"dimensions":["n","m"],"domain_tags":["matrix"],"hard_prunable":true,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"name":"n","sort":"Nat"},{"name":"m","sort":"Nat"},{"dim_m":"m","dim_n":"n","name":"A","sort":"Mat"}]}
PSD	∀ A : Matrix (Fin 2) (Fin 2) ℝ, Matrix.PosSemidef A → 0 ≤ Matrix.trace A	54fc6dc3a3df506dd1cfbac455bfdec513a72ee3e582da8449e1b12c1e6f5c79	{"assumptions":[{"args":[{"op":"var","sort":"Mat","value":"A"}],"op":"pos_semidef","sort":"Prop"}],"conclusion":{"args":[{"op":"num","sort":"Real","value":"0"},{"args":[{"op":"var","sort":"Mat","value":"A"}],"op":"trace","sort":"Real"}],"op":"≤","sort":"Prop"},"domain_tags":["matrix","psd"],"hard_prunable":true,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"2","dim_n":"2","name":"A","sort":"Mat"}]}
Convex	∀ (f : ℝ → ℝ) (h : ConvexOn ℝ Set.univ f), f 1 = 2	b21d359aa7f866544cbcf6b377f44cead568dccd748946d3a035fbe643746287	{"assumptions":[{"args":[{"op":"set_univ","sort":"Set"},{"op":"var","sort":"RealFun","value":"f"}],"op":"convex_on","sort":"Prop"}],"conclusion":{"args":[{"args":[{"op":"var","sort":"RealFun","value":"f"},{"op":"num","sort":"Real","value":"1"}],"op":"fun_apply","sort":"Real"},{"op":"num","sort":"Real","value":"2"}],"op":"=","sort":"Prop"},"domain_tags":["convex"],"hard_prunable":false,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"name":"f","sort":"RealFun"}]}
VecFun	∀ (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ), ConvexOn ℝ {z | 0 ≤ z 0} f → f x ≥ 0	47d922f2af495307420624498becc319af346fa6c44fc1403df69f4fc0d82351	{"assumptions":[{"args":[{"args":[{"args":[{"op":"num","sort":"Real","value":"0"},{"args":[{"op":"var","sort":"PiVec","value":"z"},{"op":"num","sort":"Fin","value":"0"}],"op":"vec_get","sort":"Real"}],"op":"≤","sort":"Prop"}],"op":"set_comp","sort":"Set","value":"z:PiVec:2"},{"op":"var","sort":"VecFun","value":"f"}],"op":"convex_on","sort":"Prop"}],"conclusion":{"args":[{"args":[{"op":"var","sort":"VecFun","value":"f"},{"op":"var","sort":"PiVec","value":"x"}],"op":"fun_apply","sort":"Real"},{"op":"num","sort":"Real","value":"0"}],"op":"≥","sort":"Prop"},"domain_tags":["convex","vector"],"hard_prunable":false,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"2","name":"f","sort":"VecFun"},{"dim_m":"2","name":"x","sort":"PiVec"}]}
Bool	∀ b : Bool, b = true ∨ b = false	bd70b2d219360aaf7f75b89f95c49409dc8daa665b22f742aa37955691bb738c	{"assumptions":[],"conclusion":{"args":[{"args":[{"op":"var","sort":"Bool","value":"b"},{"op":"true","sort":"Bool"}],"op":"=","sort":"Prop"},{"args":[{"op":"var","sort":"Bool","value":"b"},{"op":"false","sort":"Bool"}],"op":"=","sort":"Prop"}],"op":"∨","sort":"Prop"},"domain_tags":["discrete"],"hard_prunable":true,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"name":"b","sort":"Bool"}]}
Fin	∀ i : Fin 2, i = 0 ∨ i = 1	c2c41881e64c06de379f8f3beb9ef386faa4ed802e4686bbb1d16237906f5740	{"assumptions":[],"conclusion":{"args":[{"args":[{"op":"var","sort":"Fin","value":"i"},{"op":"num","sort":"Fin","value":"0"}],"op":"=","sort":"Prop"},{"args":[{"op":"var","sort":"Fin","value":"i"},{"op":"num","sort":"Fin","value":"1"}],"op":"=","sort":"Prop"}],"op":"∨","sort":"Prop"},"domain_tags":["discrete"],"hard_prunable":true,"quantifier_class":"universal","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"2","name":"i","sort":"Fin"}]}
FinExists	∀ x : Fin 2 → ℝ, ∃ i, x i = 0	9e64f41b848af365e0f6a427f10098f9ef7b1841639e45d842db4c231bdfea1c	{"assumptions":[],"conclusion":{"args":[{"args":[{"args":[{"op":"var","sort":"PiVec","value":"x"},{"op":"var","sort":"Fin","value":"i"}],"op":"vec_get","sort":"Real"},{"op":"num","sort":"Real","value":"0"}],"op":"=","sort":"Prop"}],"op":"fin_exists","sort":"Prop","value":"i:Fin:2"},"domain_tags":["recourse","vector"],"hard_prunable":false,"quantifier_class":"forall_exists","schema_version":"ar.sublemma_ir.v2","variables":[{"dim_m":"2","name":"x","sort":"PiVec"}]}
Exists	∃ y : ℝ, y = 1	62a6f73e38f67135d513bcb4b9ffd157257ca5204ec971d28f27949a554e0cd5	{"assumptions":[],"conclusion":{"args":[{"args":[{"op":"var","sort":"Real","value":"y"},{"op":"num","sort":"Real","value":"1"}],"op":"=","sort":"Prop"}],"op":"exists","sort":"Prop","value":"y:Real"},"hard_prunable":false,"quantifier_class":"exists","schema_version":"ar.sublemma_ir.v2","variables":[]}
False	False	d1f4230fefe8c2089969176c70a1e46b046741c03f3e69d688ed7a5c789cb2df	{"assumptions":[],"conclusion":{"op":"False","sort":"Prop"},"schema_version":"ar.sublemma_ir.v1","variables":[]}
`

func checkSpec(statement string) SubLemmaCheckSpec {
	return SubLemmaCheckSpec{SchemaVersion: SubLemmaCheckSchema, StatementRef: StatementRef{NodeID: "helper", NodeRevision: 1, LeanStatementSHA256: digest([]byte(statement))}, LeanStatement: statement, Kind: "auto"}
}

func TestLeanToFalsifyIR(t *testing.T) {
	ir, err := TranslateLeanStatement(typedStatement)
	must(t, err)
	if ir.SHA256() != typedDigest || len(ir.Assumptions) != 2 || ir.Conclusion.Op != "∧" || ir.Variables[1].Sort != "Int" {
		t.Fatal("wire IR drift", ir.SHA256(), string(canonical(t, ir)))
	}
	for _, s := range []string{"∀ x : ℝ, x >= 0 -> x < 0", "∀ (x y : ℤ), -x^2 < y ∨ x / 2 = y", "∀ n : ℕ, n - 1 < n", "∀ x : ℝ, min x 2 ≤ max x 2", "False"} {
		ir, err = TranslateLeanStatement(s)
		must(t, err)
		if !hashes(ir.SHA256()) {
			t.Fatalf("invalid digest: %s", s)
		}
	}
	for _, s := range []string{"∀ x : ℤ, x = y", "∀ x : ℝ, Real.sqrtx ≤ 0", "∀ x : Sum ℤ ℕ, x = x", "Function.Injective f", "∀ f : ℝ → ℝ, f 1 = 2", "∀ (x x : ℝ), x = 1", "∀ x : ℝ, x--1 = 0", "∀ n : ℕ, -n < 0", "∀ x : ℤ, x ^ x = x", "1 = 2 = 3", "1 = 2; #eval", "__import__('os')", "1 = 1 )", "∀ x : ℝ, x", strings.Repeat("¬", 99) + "False"} {
		if _, err := TranslateLeanStatement(s); !errors.Is(err, ErrUnsupportedStatement) {
			t.Errorf("accepted %q: %v", s, err)
		}
	}
}

func TestLongSumIRParity(t *testing.T) {
	statement := "∀ (x y : ℤ), " + strings.Repeat("x * y + ", 96) + "x ≥ 0"
	ir, err := TranslateSubLemma(checkSpec(statement))
	must(t, err)
	if got := ir.SHA256(); got != "6b813de0e753ad007f61f3413feac5b4df9a151bfcc7208ca348d8848ccbe291" {
		t.Fatalf("long sum wire drift: %s", got)
	}
}

func TestIRNodeBudget(t *testing.T) {
	leaf := &IRTerm{Op: "True", Sort: "Prop"}
	ir := SubLemmaIR{Conclusion: leaf, Assumptions: slices.Repeat([]*IRTerm{leaf}, 2047)}
	inspectIR(&ir, map[string]bool{}, map[string]bool{}, nil)
	ir.Assumptions = append(ir.Assumptions, leaf)
	defer func() {
		if r := recover(); r != ErrUnsupportedStatement {
			t.Fatalf("expected node budget rejection, got %v", r)
		}
	}()
	inspectIR(&ir, map[string]bool{}, map[string]bool{}, nil)
}

func TestWireGoldens(t *testing.T) {
	rows := strings.Split(strings.TrimSpace(wireGoldens), "\n")
	if len(rows) != 17 {
		t.Fatal("missing golden")
	}
	for _, row := range rows {
		fields := strings.Split(row, "\t")
		if len(fields) != 4 {
			t.Fatal("invalid golden")
		}
		name, statement, sha, raw := fields[0], fields[1], fields[2], fields[3]
		t.Run(name, func(t *testing.T) {
			ir, err := TranslateSubLemma(checkSpec(statement))
			must(t, err)
			if string(canonical(t, ir)) != raw || ir.SHA256() != sha {
				t.Fatalf("wire drift: %s %s", ir.SHA256(), canonical(t, ir))
			}
			v1 := oneOf(name, "F1", "F2", "False")
			discrete := oneOf(name, "F1", "F2", "Bool", "Fin")
			hard := !oneOf(name, "Exists", "FinExists", "Convex", "VecFun", "D4")
			if (ir.SchemaVersion == SubLemmaIRSchema) != v1 || ir.IsDiscrete() != discrete || ir.IsHardPrunable() != hard || slices.Contains(ir.EffectiveDomainTags(), "discrete") != discrete {
				t.Fatal("wrong derived classification")
			}
			if v1 && (ir.HardPrunable != nil || ir.DomainTags != nil || ir.QuantifierClass != "") {
				t.Fatal("v1 wire polluted")
			}
		})
	}
}

func fakeReplay(_ context.Context, s SubLemmaCheckSpec, ir SubLemmaIR, w map[string]string) (*KernelReplayReceipt, error) {
	o := replaySources(s, ir, w)
	r := &KernelReplayReceipt{SchemaVersion: KernelReplayReceiptSchema, StatementRef: s.StatementRef, LeanStatement: s.LeanStatement, ChallengeSource: verifier.RefutationChallenge, ExpectedTypeSource: string(o.ExpectedType), SolutionSource: string(o.Source), ExpectedTypeSHA256: digest(o.ExpectedType), SourceSHA256: digest(o.Source), Witness: w}
	r.VerifierReceipt = verifier.Receipt{Status: "verified", SandboxEnforced: true, ComparatorPass: true, LeancheckerPass: true, TargetDecl: o.Decl, ChallengeSHA256: digest([]byte(r.ChallengeSource)), ExpectedTypeSHA256: r.ExpectedTypeSHA256, SolutionFiles: []verifier.FileDigest{{SHA256: r.SourceSHA256}}}
	return r, r.Validate()
}
func (f Falsifier) check(ctx context.Context, branch string, s SubLemmaCheckSpec, invoke func(context.Context, []byte) ([]byte, error)) (SubLemmaScreenRecord, error) {
	if s.Kind == "auto" {
		s.Kind = "smt2_structured"
	}
	c := cascade{now: time.Now, replay: fakeReplay, search: func(ctx context.Context, b string, _ SubLemmaCheckSpec, ir SubLemmaIR, in []byte) (solverResult, error) {
		raw, err := invoke(ctx, in)
		if err != nil {
			return solverResult{}, err
		}
		return decodeCandidate(raw, b, ir)
	}}
	d, err := f.run(ctx, branch, s, c)
	return d.Screen, err
}
func TestKernelReplayBinding(t *testing.T) {
	auth := testAuthority(t)
	for _, statement := range []string{"False", "∀ n : ℕ, n = 0"} {
		s := checkSpec(statement)
		ir, err := TranslateSubLemma(s)
		must(t, err)
		w := map[string]string{}
		if statement != "False" {
			w["n"] = "1"
		}
		r, err := fakeReplay(t.Context(), s, ir, w)
		must(t, err)
		screen := SubLemmaScreenRecord{SchemaVersion: SubLemmaScreenSchema, StatementRef: s.StatementRef, BranchID: "b01", Verdict: "falsified", SolverBackend: "z3", SandboxEnforced: true, WitnessReplayed: true, Witness: w, IRSHA256: ir.SHA256(), KernelReplaySHA256: r.SHA256(), TimestampUTC: testTime}
		e := KernelReplayEnvelope{SchemaVersion: KernelReplayEnvelopeSchema, Receipt: *r}
		if e.VerifyForScreen(auth.Policy, screen) == nil {
			t.Fatal("unsigned replay")
		}
		e.Signature, err = novelty.SignV3(auth.TrustDir, auth.Policy, novelty.V4KernelReplay, *r)
		must(t, err)
		must(t, e.VerifyForScreen(auth.Policy, screen))
		for _, change := range []func(*SubLemmaScreenRecord){func(x *SubLemmaScreenRecord) { x.NodeRevision++ }, func(x *SubLemmaScreenRecord) { x.NodeID = "other" }, func(x *SubLemmaScreenRecord) { x.Witness = map[string]string{"n": "2"} }, func(x *SubLemmaScreenRecord) { x.KernelReplaySHA256 = digest(nil) }} {
			bad := screen
			change(&bad)
			if e.VerifyForScreen(auth.Policy, bad) == nil {
				t.Fatal("substitution", bad)
			}
		}
		r.ExpectedTypeSource = strings.TrimSpace(r.ExpectedTypeSource) + " ∨ True\n"
		r.ExpectedTypeSHA256 = digest([]byte(r.ExpectedTypeSource))
		r.VerifierReceipt.ExpectedTypeSHA256 = r.ExpectedTypeSHA256
		if r.Validate() == nil {
			t.Fatal("weakened negation accepted")
		}
	}
}

func TestIRV2Classification(t *testing.T) {
	for _, tc := range []struct {
		s, tags string
		hard    bool
	}{
		{"∀ n : ℕ, √2 = 0", "", true},
		{"∀ x : Fin 9 → ℝ, norm x ≥ 0", "vector", false},
		{"∀ x : EuclideanSpace ℝ (Fin 8), norm x ≥ 0", "soc vector", true},
		{"∀ x : Fin 3 → ℝ, √(∑ i, (x i)^2) ≤ 1", "polyhedral soc vector", true},
		{"∀ A : Matrix (Fin 5) (Fin 5) ℝ, A.PosDef → A.IsSymm", "matrix psd", false},
		{"∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ), A *ᵥ x ≤ y", "matrix polyhedral vector", true},
		{"∀ (x : Fin 4 → ℝ) (y : EuclideanSpace ℝ (Fin 4)), x 0 = y 0", "vector", true},
		{"∀ x : Fin 4 → ℝ, (∀ i, (x i)^2 ≥ 0) → True", "vector", true},
		{"∀ n : ℕ, ∃ (i : Fin n), i = 0", "discrete recourse", false},
		{"∀ (x : ℝ) (h : x ≥ 0), x = 1", "", true},
		{"∀ f : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) f → f 0 ≤ 1", "convex", false},
		{"∀ f : ℝ → ℝ, IsLinearMap ℝ f → f 0 = 0", "convex", false},
		{"∀ f : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) f → f 1 > 0", "convex", false},
		{"∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (h : Matrix.PosSemidef A), A.IsSymm", "matrix psd", true},
		{"∀ (A : Matrix (Fin 2) (Fin 3) ℝ) (x : Fin 3 → ℝ), A *ᵥ x ≤ 0", "matrix polyhedral vector", true},
		{"∀ (A B : Matrix (Fin 2) (Fin 2) ℝ), Matrix.trace ((A + B)ᵀ * (2 • A - B)) = 0", "matrix", true},
		{"∀ (x y : Fin 2 → ℝ), dotProduct (2 • x - y) (x + y) = 0", "vector", true},
	} {
		ir, err := TranslateLeanStatement(tc.s)
		if err != nil || ir.IsHardPrunable() != tc.hard || strings.Join(ir.EffectiveDomainTags(), " ") != tc.tags {
			t.Errorf("%s: %+v %v", tc.s, ir, err)
		}
	}
	for _, pair := range [][2]string{
		{"(∀ i, 0 ≤ x i) → True", "(∀ (i : Fin 2), 0 ≤ x i) → True"},
		{"∃ i, x i = 1", "∃ i : Fin 2, x i = 1"},
		{"(∑ i, x i) ≤ 1", "(∑ i : Fin 2, x i) ≤ 1"},
		{"(∑ i, 1) = 2", "(∑ i : Fin 2, 1) = 2"},
		{"norm x ≥ 0", "‖x‖ ≥ 0"},
	} {
		a, err := TranslateLeanStatement("∀ x : Fin 2 → ℝ, " + pair[0])
		must(t, err)
		b, err := TranslateLeanStatement("∀ x : Fin 2 → ℝ, " + pair[1])
		must(t, err)
		if a.SHA256() != b.SHA256() {
			t.Fatal(pair)
		}
	}
}

func TestIRV2RejectionsAndLimits(t *testing.T) {
	var outer, scoped string
	for i := range 24 {
		outer += fmt.Sprintf(" x%d", i)
	}
	for i := range 16 {
		scoped += fmt.Sprintf("∃ i%d : Fin 2, ", i)
	}
	for _, s := range []string{"∀" + outer + " : Bool, True", scoped + "True", strings.Repeat("True → ", 511) + "True", strings.Repeat(" ", 16380) + "True"} {
		_, err := TranslateLeanStatement(s)
		must(t, err)
	}
	for _, s := range []string{
		"∀ x : Fin 2 → ℝ, (∑ x, x) = 1", "∀ x : Fin 2 → ℝ, ∃ i, ∃ i, x i = 0",
		"∀ x : Fin 2 → ℝ, (∑ i, x i) = x i", "∀ (x : Fin 2 → ℝ) (y : Fin 3 → ℝ), ∃ i, x i = y i",
		"∀ (x : Fin 2 → ℝ) (y : Fin 3 → ℝ), (∑ i, 1) = 2", "∃ i, True", "(∑ i, 1) = 0",
		"∀ (x : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 2)), x = y",
		"∀ (x : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 2)), ‖x + y‖ ≤ 1",
		"∀ (x : Fin 2 → ℝ) (i : Fin 3), x i = 0", "∀ x : Fin 2 → ℝ, x 2 = 0",
		"∀ (x : Fin 2 → ℝ) (j : Fin 3), ∃ i, i = j ∧ x i = 0",
		"∀ A : Matrix (Fin 2) (Fin 3) ℝ, A.PosSemidef", "∀ A : Matrix (Fin 9) (Fin 1) ℝ, True",
		"∀ f : (Fin 2 → ℝ) → ℝ, True", "∀ f g : ℝ → ℝ, ConvexOn ℝ Set.univ f → g 1 = 0",
		"∀ i : Fin n, i = 0", "∀ i : Fin 0, True", "∀ x : Fin 17 → ℝ, True", "∀ b : Bool, b = 0",
		"∀ (x : ℝ) (h : x ≥ 0) (h : x ≤ 1), True", "True /- x -/", "True -- comment",
		"∀" + outer + " extra : Bool, True", scoped + "∃ j : Fin 2, True", strings.Repeat("True → ", 512) + "True", strings.Repeat(" ", 16381) + "True",
	} {
		if _, err := TranslateLeanStatement(s); !errors.Is(err, ErrUnsupportedStatement) {
			t.Errorf("accepted %q", s)
		}
	}
}

func TestWitnessTypedV2(t *testing.T) {
	ir, err := TranslateLeanStatement("False")
	must(t, err)
	if !witnessTypedV2(ir, map[string]string{}) || witnessTypedV2(ir, map[string]string{"x": "0"}) {
		t.Fatal("empty assignment")
	}
	ir, err = TranslateLeanStatement("∀ (n : ℕ) (i : Fin n) (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin n) (Fin 2) ℝ) (b : Bool) (r : ℝ) (z : ℤ), True")
	must(t, err)
	valid := map[string]string{"n": "2", "i": "1", "x": `["1/2","-3"]`, "y": `["1","0"]`, "A": `[["1","0"],["0","2"]]`, "b": "false", "r": "-3/2", "z": "-1"}
	if !witnessTypedV2(ir, valid) {
		t.Fatal("valid composite")
	}
	for k, bad := range map[string][]string{
		"n": {"0", "02", "17", "-1"}, "i": {"2", "-1", "1/2"}, "b": {"1", "True"}, "r": {"2/4", "1/1", "0.5", "-0", "1/0", strings.Repeat("9", 257)}, "z": {"1/2", "1.0"},
		"x": {`["1"]`, `[1,2]`, `["1", "2"]`, `["2/4","1"]`}, "y": {`["0","\u0031"]`}, "A": {`[["1"],["2","3"]]`, `["1","2"]`, `[["1","0"],["1/2","2/4"]]`},
	} {
		for _, raw := range bad {
			w := maps.Clone(valid)
			w[k] = raw
			if witnessTypedV2(ir, w) {
				t.Error(k, raw)
			}
		}
	}
	delete(valid, "i")
	valid["other"] = "1"
	if witnessTypedV2(ir, valid) {
		t.Fatal("wrong keys")
	}
	ir, err = TranslateLeanStatement("∀ f : ℝ → ℝ, IsLinearMap ℝ f")
	must(t, err)
	if witnessTypedV2(ir, map[string]string{"f": "fn:x"}) {
		t.Fatal("function witness")
	}
}

func TestSMTCoreSymbols(t *testing.T) {
	ir, err := TranslateLeanStatement("∀ (distinct xor : ℤ), distinct < xor")
	must(t, err)
	if got := ir.Conclusion.smt(); got != "(< |distinct| |xor|)" {
		t.Fatal(got)
	}
}

func TestExactModelBinding(t *testing.T) {
	s := checkSpec("∀ x : ℝ, x ≥ 0 → x ^ 2 ≥ 0")
	s.Kind = "smt2_structured"
	s.Variables = []SolverVariable{{Name: "x", Sort: "Real"}}
	s.Assumptions = []string{"(>= x 0)"}
	s.Conclusion = "x**2 >= 0"
	s.SMT2Conclusion = "(>= (^ x 2) 0)"
	ir, err := TranslateSubLemma(s)
	must(t, err)
	if ir.Conclusion.smt() != s.SMT2Conclusion {
		t.Fatal(ir.Conclusion.smt())
	}
	for _, mutate := range []func(*SubLemmaCheckSpec){
		func(s *SubLemmaCheckSpec) { s.Conclusion = "x**2 < 0" },
		func(s *SubLemmaCheckSpec) { s.Conclusion = "x**2 >= y" },
		func(s *SubLemmaCheckSpec) { s.Assumptions = nil },
		func(s *SubLemmaCheckSpec) { s.Assumptions = []string{"x > 0"} },
		func(s *SubLemmaCheckSpec) { s.Variables = []SolverVariable{{Name: "x", Sort: "Int"}} },
		func(s *SubLemmaCheckSpec) { s.SMT2Conclusion = "(not (>= (^ x 2) 0))" },
		func(s *SubLemmaCheckSpec) { s.SMT2Conclusion += " (assert false)" },
		func(s *SubLemmaCheckSpec) { s.Kind = "unsupported_abstract" },
	} {
		bad := s
		mutate(&bad)
		if _, err := TranslateSubLemma(bad); !errors.Is(err, ErrTranslationMismatch) {
			t.Fatalf("accepted model override %+v", bad)
		}
	}
	s.LeanStatement = "False"
	if _, err := TranslateSubLemma(s); !errors.Is(err, ErrInvalid) {
		t.Fatal("unbound Lean statement")
	}
}

func TestSolverBridgeRejectsFalseAuthority(t *testing.T) {
	s := checkSpec("∀ n : ℕ, n - 1 < n")
	ir, err := TranslateSubLemma(s)
	must(t, err)
	valid := solverResult{Verdict: "falsified", IRSHA256: ir.SHA256(), SolverBackend: "z3", Witness: map[string]string{"n": "0"}, WitnessReplayed: true}
	for _, tc := range []struct {
		want   string
		change func(*SubLemmaCheckSpec, *solverResult)
	}{
		{"falsified", func(*SubLemmaCheckSpec, *solverResult) {}},
		{"inconclusive_unreplayed", func(_ *SubLemmaCheckSpec, r *solverResult) { r.WitnessReplayed = false }},
		{"inconclusive_unreplayed", func(_ *SubLemmaCheckSpec, r *solverResult) { r.Witness = map[string]string{"n": "-1"} }},
		{"inconclusive_unreplayed", func(_ *SubLemmaCheckSpec, r *solverResult) { r.Witness = map[string]string{} }},
		{"inconclusive_translation_mismatch", func(_ *SubLemmaCheckSpec, r *solverResult) { r.IRSHA256 = digest(nil) }},
		{"inconclusive_translation_mismatch", func(s *SubLemmaCheckSpec, _ *solverResult) { s.Conclusion = "n - 1 ≥ n" }},
		{"inconclusive_unsupported", func(s *SubLemmaCheckSpec, _ *solverResult) { *s = checkSpec("Function.Injective f") }},
		{"inconclusive_empty_domain", func(s *SubLemmaCheckSpec, r *solverResult) {
			s.Kind = "finite_grid"
			s.Variables = []SolverVariable{{Name: "n", Sort: "Nat"}}
			r.SolverBackend = s.Kind
		}},
	} {
		candidate, result := s, valid
		tc.change(&candidate, &result)
		got, err := (Falsifier{}).check(t.Context(), "b02", candidate, func(_ context.Context, raw []byte) ([]byte, error) {
			var decoded SubLemmaCheckSpec
			must(t, Decode(raw, &decoded))
			return canonical(t, result), nil
		})
		must(t, err)
		if got.Verdict != tc.want || got.StatementRef != candidate.StatementRef || got.SolverBackend != "" && !got.SandboxEnforced || got.WitnessReplayed != (tc.want == "falsified") {
			t.Fatalf("want %s: %+v", tc.want, got)
		}
	}
}

func TestInterleavedReplayArguments(t *testing.T) {
	for statement, want := range map[string]string{
		"∀ (x : ℕ) (hx : x = 0) (y : ℕ), y = 0":                   " (0) (by decide) (1)",
		"∀ (x y : ℕ) (hx : (x = 0)) (hy : y = 1), ∀ z : ℕ, z = 0": " (0) (1) (by decide) (by decide) (2)",
		"∀ x : ℕ, ∀ y : ℕ, x = 0 → y = 0":                         " (0) (1)",
	} {
		s := checkSpec(statement)
		ir, err := TranslateSubLemma(s)
		must(t, err)
		before := ir.SHA256()
		o := replaySources(s, ir, map[string]string{"x": "0", "y": "1", "z": "2"})
		if !strings.Contains(string(o.Source), "have bad := h"+want+"\n") || ir.SHA256() != before {
			t.Fatal(string(o.Source))
		}
	}
}

func TestFalsifierTotalRouting(t *testing.T) {
	const discrete = "∀ n : ℕ, n = 0"
	const continuous = "∀ x : ℝ, x = 0"
	const soft = "∀ x : ℝ, ∃ y : ℝ, y = x"
	type row struct{ kind, statement, outcomes, backends, verdict, warning string }
	cases := []row{
		{"auto", "CategoryTheory.Functor F", "", "", "inconclusive_unsupported", ""},
		{"unsupported_abstract", discrete, "", "", "inconclusive_translation_mismatch", ""},
		{"plausible", continuous, "", "", "inconclusive_unsupported", ""},
		{"plausible", discrete, "+", "plausible", "falsified", ""},
		{"plausible", discrete, "-", "plausible", "inconclusive_unreplayed", ""},
		{"plausible", discrete, "!", "plausible", "inconclusive_timeout", ""},
		{"auto", discrete, "+", "plausible", "falsified", ""},
		{"auto", discrete, "!", "plausible", "inconclusive_timeout", ""},
		{"auto", discrete, "L", "plausible", "inconclusive_unreplayed", ""},
		{"auto", continuous, "L", "z3", "inconclusive_unreplayed", ""},
		{"auto", continuous, "!", "z3", "inconclusive_timeout", ""},
		{"auto", discrete, "-+", "plausible z3", "falsified", ""},
		{"auto", discrete, "-??", "plausible z3 numeric", "inconclusive_unreplayed", ""},
		{"auto", discrete, "E?E", "plausible z3 numeric", "inconclusive_error", ""},
		{"auto", discrete, "T?T", "plausible z3 numeric", "inconclusive_timeout", ""},
		{"auto", discrete, "?S", "plausible z3", "survived", ""},
		{"auto", continuous, "U", "z3", "inconclusive_empty_domain", "exact_unsat"},
		{"auto", continuous, "S", "z3", "survived", ""},
		{"auto", continuous, "+", "z3", "falsified", ""},
		{"auto", continuous, "?+", "z3 numeric", "falsified", ""},
		{"auto", continuous, "P?", "z3 numeric", "inconclusive_unreplayed", ""},
		{"auto", continuous, "-T", "z3 numeric", "inconclusive_unreplayed", ""},
		{"auto", continuous, "--", "z3 numeric", "inconclusive_unreplayed", "numerical_violation"},
		{"auto", continuous, "EU", "z3 numeric", "inconclusive_empty_domain", "numerical_phase1"},
		{"auto", soft, "??", "z3 numeric", "inconclusive_unknown", ""},
		{"auto", soft, "+?", "z3 numeric", "inconclusive_unknown", ""},
		{"auto", soft, "PT", "z3 numeric", "inconclusive_timeout", ""},
		{"auto", soft, "?P", "z3 numeric", "inconclusive_unreplayed", "numerical_violation"},
		{"numeric", soft, "+", "numeric", "inconclusive_unreplayed", "numerical_violation"},
		{"numeric", discrete, "U", "numeric", "inconclusive_empty_domain", "numerical_phase1"},
		{"numeric", continuous, "!", "numeric", "inconclusive_timeout", "numerical_violation"},
		{"numeric", continuous, "-", "numeric", "inconclusive_unreplayed", "numerical_violation"},
		{"numeric", continuous, "P", "numeric", "inconclusive_unreplayed", "numerical_violation"},
		{"numeric", "False", "+", "numeric", "falsified", ""},
	}
	for kind, b := range map[string]string{"plausible": "plausible", "smt2_structured": "z3", "sympy": "sympy", "finite_grid": "finite_grid", "numeric": "numeric"} {
		for code, want := range map[string]string{"?": "inconclusive_unknown", "E": "inconclusive_error", "T": "inconclusive_timeout"} {
			cases = append(cases, row{kind, discrete, code, b, want, ""})
		}
		if oneOf(b, "plausible", "numeric") {
			continue
		}
		for code, want := range map[string]string{"+": "falsified", "-": "inconclusive_unreplayed", "!": "inconclusive_timeout", "P": "inconclusive_unreplayed", "S": "survived", "U": "inconclusive_empty_domain"} {
			warning := ""
			if code == "U" && b != "finite_grid" {
				warning = "exact_unsat"
			}
			cases = append(cases, row{kind, discrete, code, b, want, warning})
		}
	}
	for _, tc := range cases {
		t.Run(tc.kind+tc.outcomes, func(t *testing.T) {
			s := checkSpec(tc.statement)
			s.Kind = tc.kind
			if s.Kind == "finite_grid" {
				s.Variables = []SolverVariable{{"n", "Nat", []string{"1"}}}
			}
			now := time.Now()
			start := now
			var calls []string
			var code byte
			c := cascade{now: func() time.Time { return now }}
			c.search = func(ctx context.Context, b string, s SubLemmaCheckSpec, ir SubLemmaIR, input []byte) (solverResult, error) {
				until, ok := ctx.Deadline()
				if !ok || until.Sub(now) > 5*time.Second || until.Sub(start) > 15*time.Second || len(calls) >= len(tc.outcomes) {
					t.Fatalf("unexpected search %s %v", b, until)
				}
				code = tc.outcomes[len(calls)]
				calls = append(calls, b)
				now = now.Add(time.Second)
				r := solverResult{SolverBackend: b, IRSHA256: ir.SHA256(), EvaluatedFeasiblePoints: 1}
				switch code {
				case '?':
					r.Verdict = "inconclusive_unknown"
				case 'S':
					r.Verdict = "survived"
				case 'T':
					r.Verdict = "inconclusive_timeout"
				case 'E':
					r.Verdict = "inconclusive_error"
				case 'U':
					r.Verdict = "inconclusive_empty_domain"
					r.EvaluatedFeasiblePoints = 0
					r.Infeasible = oneOf(b, "sympy", "z3")
					if b == "numeric" {
						r.Diagnostic = &numericDiagnostic{DefectClass: "infeasible_hypotheses", Residual: .25, Scale: 1}
					}
				default:
					r.Verdict = "falsified"
					r.WitnessReplayed = true
					r.Witness = map[string]string{}
					for _, v := range ir.Variables {
						r.Witness[v.Name] = "1"
					}
					if code == 'P' {
						r.Verdict = "inconclusive_unreplayed"
						r.Witness = nil
						r.WitnessReplayed = false
					}
					if b == "numeric" {
						r.Diagnostic = &numericDiagnostic{DefectClass: "general_numeric_violation", Margin: .5, Scale: 1}
					}
				}
				return r, nil
			}
			c.replay = func(ctx context.Context, s SubLemmaCheckSpec, ir SubLemmaIR, w map[string]string) (*KernelReplayReceipt, error) {
				end, _ := ctx.Deadline()
				if end.Sub(start) != 30*time.Second || !ir.IsHardPrunable() {
					t.Fatal(end, ir)
				}
				switch code {
				case '+':
					return fakeReplay(ctx, s, ir, w)
				case 'L':
					now = start.Add(17 * time.Second)
				case '!':
					now = end
				case '-':
				default:
					t.Fatal("unfiltered candidate")
				}
				return nil, ErrInvalid
			}
			d, err := (Falsifier{}).run(t.Context(), "b01", s, c)
			must(t, err)
			r := d.Screen
			var round SubLemmaScreenRecord
			must(t, Decode(canonical(t, r), &round))
			must(t, round.Validate())
			backend, warning := "", ""
			if len(calls) > 0 {
				backend = calls[len(calls)-1]
			}
			if len(d.Warnings) > 0 {
				warning = d.Warnings[0].EvidenceKind
				must(t, d.Warnings[0].Validate())
			}
			if strings.Join(calls, " ") != tc.backends || backend != r.SolverBackend || r.Verdict != tc.verdict || tc.warning != warning || (d.Replay != nil) != (r.Verdict == "falsified") {
				t.Fatalf("%+v got %+v %v", tc, d, calls)
			}
		})
	}
}

func TestFalsifierSearchCutoffAndBudget(t *testing.T) {
	s := checkSpec("∀ n : ℕ, n = 0")
	ir, err := TranslateSubLemma(s)
	must(t, err)
	for _, out := range []string{"Unable to find a counter-example", "bad import", "Found a counter-example!\nn := 3\n-------------------"} {
		r := parsePlausible(out, ErrInvalid, ir)
		if (r.Verdict == "falsified") != strings.HasPrefix(out, "Found") || (r.Verdict == "inconclusive_error") != (out == "bad import") {
			t.Fatal(r)
		}
	}
	now := time.Now()
	calls := 0
	c := cascade{now: func() time.Time { return now }, search: func(ctx context.Context, b string, _ SubLemmaCheckSpec, _ SubLemmaIR, _ []byte) (solverResult, error) {
		end, _ := ctx.Deadline()
		if end.Sub(now) != 2*time.Second {
			t.Fatal(end)
		}
		now = end
		calls++
		return solverResult{Verdict: "inconclusive_unknown"}, nil
	}}
	d, err := (Falsifier{Timeout: 4 * time.Second}).run(t.Context(), "b01", s, c)
	must(t, err)
	if calls != 1 || d.Screen.Verdict != "inconclusive_unknown" || d.Screen.SolverBackend != "plausible" {
		t.Fatal(d)
	}
	b := testBudget(t, t.TempDir())
	lsp, err := b.AcquireInteractive(t.Context())
	must(t, err)
	defer lsp.Close()
	batch, err := b.AcquireBatch(t.Context())
	must(t, err)
	defer batch.Close()
	f := Falsifier{Budget: b}
	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Millisecond)
	defer cancel()
	if _, err = f.replay(ctx, s, ir, map[string]string{"n": "1"}); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatal("escaped third slot", err)
	}
	ctx, cancel = context.WithCancel(t.Context())
	cancel()
	if _, err = f.Check(ctx, "b01", s); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
}

func TestSolverResourceReceipts(t *testing.T) {
	// Exercise the real status decoder and process exit, even in offline CI
	// where nested namespaces are unavailable. A status-less exit is not proof.
	const monitor = `
if [ "$1" != missing ]; then
  printf '{"child-pid":%s,"pid-namespace":42,"net-namespace":43}\n' "$$" >&3
  printf '{"exit-code":%s}\n' "$1" >&3
fi
exit "$2"`
	for _, tc := range []struct {
		receipt, code     string
		deadline, timeout bool
	}{
		{"152", "152", false, true}, {"137", "137", false, true}, {"134", "134", false, true},
		{"1", "1", true, true}, {"1", "1", false, false}, {"missing", "137", false, false},
		{"134", "137", false, false},
	} {
		got, err := (Falsifier{}).check(t.Context(), "b01", checkSpec("False"), func(ctx context.Context, _ []byte) ([]byte, error) {
			cmd := exec.CommandContext(ctx, "/bin/sh", "-c", monitor, "monitor", tc.receipt, tc.code)
			p, err := startDomain(cmd, &domainBinds{})
			must(t, err)
			err = p.wait()
			if tc.deadline {
				var cancel context.CancelFunc
				ctx, cancel = context.WithTimeout(ctx, 0)
				defer cancel()
			}
			return nil, p.outcome(ctx, err)
		})
		if tc.timeout {
			must(t, err)
			if got.Verdict != "inconclusive_timeout" || !got.SandboxEnforced || got.WitnessReplayed {
				t.Fatal(tc, got)
			}
		} else if err == nil && (tc.receipt != "1" || got.Verdict != "inconclusive_error") {
			t.Fatal("unconfirmed resource exit accepted", tc, got)
		}
	}
}

func TestSolverLimitsAndRuntime(t *testing.T) {
	s := checkSpec("False")
	for _, d := range []time.Duration{-1, 30*time.Second + 1} {
		if _, err := (Falsifier{Timeout: d}).Check(t.Context(), "b01", s); !errors.Is(err, ErrInvalid) {
			t.Fatal("bad timeout", err)
		}
	}
	got, err := (Falsifier{Timeout: 10 * time.Millisecond}).check(t.Context(), "b01", s, func(ctx context.Context, _ []byte) ([]byte, error) { <-ctx.Done(); return nil, ctx.Err() })
	must(t, err)
	if got.Verdict != "inconclusive_timeout" || got.WitnessReplayed {
		t.Fatal(got)
	}
	args := solverArgs("4", "5", "6")
	for _, required := range []string{"--unshare-net", "--unshare-pid", "--die-with-parent", "--clearenv", "--ro-bind-fd", "/opt/venv-site", "PYTHONPATH", "--cpu=6:6", "--as=2147483648:2147483648", "/usr/bin/python3", "-B", "-s"} {
		if !slices.Contains(args, required) {
			t.Fatal("unsafe sandbox", args)
		}
	}
	if strings.Contains(strings.Join(args, " "), "--ro-bind / /") {
		t.Fatal("broad root bind")
	}
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	out := &toolOutput{remaining: toolLimit, cancel: cancel}
	_, err = (outputStream{out, true}).Write(make([]byte, toolLimit))
	must(t, err)
	_, err = (outputStream{out, false}).Write([]byte("!"))
	must(t, err)
	if !out.overflow || ctx.Err() == nil {
		t.Fatal("aggregate output not bounded")
	}
	base := t.TempDir()
	site := filepath.Join(base, ".venv/lib/python3.12/site-packages")
	must(t, os.MkdirAll(filepath.Dir(site), 0700))
	must(t, os.Symlink(t.TempDir(), site))
	if _, err := pinSite(base); err == nil {
		t.Fatal("aliased venv")
	}
}

// Exercise the installed dependencies as well when the host Lean checkout is
// provided. The offline suite above never needs either solver in its image.
func TestFalsifierRequiresTrustedRuntime(t *testing.T) {
	f := Falsifier{Runtime: ToolRuntime{RuntimeRoot: t.TempDir()}}
	if _, err := f.Check(t.Context(), "b01", checkSpec("False")); err == nil {
		t.Fatal("missing trusted runtime")
	}
	if root := os.Getenv("AR_V6_TEST_LEAN_ROOT"); root != "" {
		f := Falsifier{Runtime: ToolRuntime{RuntimeRoot: filepath.Dir(filepath.Dir(root))}}
		for _, script := range []string{"kill -XCPU $$", "kill -ABRT $$", "kill -KILL $$", "sleep 10"} {
			limit := Falsifier{Timeout: 2 * time.Second}
			got, err := limit.check(t.Context(), "b01", checkSpec("False"), func(ctx context.Context, _ []byte) ([]byte, error) {
				args := append(domainArgs(), "--", "/bin/sh", "-c", script)
				return runDomain(ctx, &domainBinds{}, args, nil)
			})
			must(t, err)
			if got.Verdict != "inconclusive_timeout" || !got.SandboxEnforced {
				t.Fatal(script, got)
			}
		}
		for _, kind := range []string{"smt2_structured", "sympy", "finite_grid"} {
			s := checkSpec(typedStatement)
			s.Kind = kind
			if kind == "finite_grid" {
				s.Variables = []SolverVariable{{"x₁", "Real", []string{"2"}}, {"y", "Int", []string{"1"}}}
			}
			d, err := f.run(t.Context(), "b01", s, cascade{time.Now, f.search, func(ctx context.Context, s SubLemmaCheckSpec, ir SubLemmaIR, w map[string]string) (*KernelReplayReceipt, error) {
				r, err := f.replay(ctx, s, ir, w)
				if err != nil {
					t.Logf("%s %v: %v", kind, w, err)
				}
				return r, err
			}})
			r := d.Screen
			must(t, err)
			if r.Verdict != "falsified" || !r.SandboxEnforced || !r.WitnessReplayed || r.IRSHA256 != typedDigest {
				t.Fatal(r)
			}
			t.Logf("%s: %s (%dms)", r.SolverBackend, r.Verdict, r.ElapsedMS)
		}
	}
}
