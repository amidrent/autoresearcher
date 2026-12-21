package admission_test

import (
	"crypto/ed25519"
	"errors"
	"testing"

	a "autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty/testdata/testkeys"
)

func TestColabAuthMatrix(t *testing.T) {
	yes, no := true, false
	for _, private := range []*bool{nil, &no, &yes} {
		for _, allow := range []*bool{nil, &no, &yes} {
			p := a.Problem{PrivateSource: private, AllowColabProver: allow}
			for _, cli := range []bool{false, true} {
				want := a.ColabAuthDecision{Source: "default_denied"}
				var wantErr error
				switch {
				case allow == &no && cli:
					wantErr = a.ErrColabExplicitlyDenied
				case allow == &no:
					want.Source = "intake_denied"
				case allow == &yes:
					want.Allowed, want.Source = true, "intake_opt_in"
				case private == &yes && cli:
					wantErr = a.ErrColabPrivateRequiresIntakeOptIn
				case private == &yes:
					want.Source = "private_default_denied"
				case cli:
					want.Allowed, want.Source = true, "cli_flag"
				}
				got, err := a.ResolveColabAuth(p, cli)
				if !errors.Is(err, wantErr) || err == nil && got != want || err != nil && got.Allowed {
					t.Fatalf("private=%v opt-in=%v flag=%v: %+v %v", private, allow, cli, got, err)
				}
			}
		}
	}
	r := runfixture.New(t)
	r.P.PrivateSource, r.P.AllowColabProver, r.P.PublicBenchmark = &no, &no, false
	r.WriteProblem(t)
	p, err := a.LoadProblem(r.Dir)
	if err != nil || p.IsPrivateSource() || p.PrivateSource == nil || p.AllowColabProver == nil || *p.AllowColabProver {
		t.Fatal("explicit false did not round-trip", err)
	}
	r.P.PrivateSource, r.P.PublicBenchmark = &yes, true
	r.WriteProblem(t)
	if _, err := a.LoadProblem(r.Dir); err == nil || r.P.Validate() == nil {
		t.Fatal("private benchmark accepted")
	}
}

func TestIntakeRejectsAuxiliaryProver(t *testing.T) {
	r := runfixture.New(t)
	pub, _, err := ed25519.GenerateKey(nil)
	if err != nil {
		t.Fatal(err)
	}
	const model = "google-ai-ultra/gemini-helium"
	r.K.P.SchemaVersion = 3
	r.K.P.RedTeamPubs["deepseek"] = pub
	r.K.P.AuxModelFamilyMap = map[string]string{model: "google"}
	testkeys.Write(t, r.K.Config.PolicyPath, r.K.P)
	if _, err := a.ValidateIntake(r.Dir, r.K.Config.PolicyPath); err != nil {
		t.Fatal("valid scientific model rejected", err)
	}
	r.P.ProverModel = model
	r.WriteProblem(t)
	if _, err := a.ValidateIntake(r.Dir, r.K.Config.PolicyPath); err == nil {
		t.Fatal("auxiliary model admitted as prover")
	}
}

func TestExplicitChallengeGoal(t *testing.T) {
	t.Parallel()
	const requested = "namespace Challenge\ndef requested_spec : Prop := True\nend Challenge\n"
	for _, tc := range []struct {
		decl, source, want string
	}{
		{"Challenge.requested_spec", requested, a.Admitted},
		{"requested_spec", requested, a.Admitted},
		{"Challenge.typo", requested + "def TargetProp : Prop := True\n", a.Reject},
		{"requested_spec", requested + "def requested_spec : Prop := True\n", a.Reject},
	} {
		r := runfixture.New(t)
		r.P.TargetDecl, r.P.ChallengeDecl = "TargetProp", tc.decl
		r.P.CanonicalParams = map[string]any{"challenge_decl": tc.decl}
		r.P.ChallengeSHA256 = runfixture.Hash([]byte(tc.source))
		r.Put(t, a.ChallengePath, []byte(tc.source))
		r.Rebind(t)
		got := evaluate(t, r, tc.want)
		if !got.NoveltyClearance || !got.FalsifySignal || got.SpecIntegrity != (tc.want == a.Admitted) {
			t.Fatalf("wrong declaration binding for %s: %+v", tc.decl, got)
		}
	}
}

func TestLeanGoalScanner(t *testing.T) {
	t.Parallel()
	const universe = "def foo.{u} : Prop := True\n"
	const multi = "namespace A.B\nend B\n" + universe + "end A\n"
	const scoped = "namespace A\nnoncomputable instance : Inhabited Nat := ⟨0⟩\nend A\n" + runfixture.Challenge
	const qualified = "namespace Challenge.A\n" + universe + "end Challenge.A\n"
	const nested = `def decoy : String := s!"{(s!"{1}", "x",
namespace Example
theorem square : True := trivial
end Example
)}"` + "\n"
	r := runfixture.New(t)
	for _, tc := range []struct {
		name, target, decl, source string
		valid                      bool
	}{
		{"universe", "TargetProp", "foo", universe, true},
		{"prefix", "TargetProp", "fo", universe, false},
		{"partial end", "TargetProp", "A.foo", multi, true},
		{"partial end not root", "TargetProp", "foo", multi, false},
		{"both segments closed", "TargetProp", "foo", qualified + universe, true},
		{"qualified explicit no prefix", "TargetProp", "A.foo", qualified, false},
		{"qualified fallback permits prefix", "A.foo", "", qualified, true},
		{"qualified exact", "TargetProp", "Challenge.A.foo", qualified, true},
		{"instance outside target", "TargetProp", "Example.square", scoped, true},
		{"instance does not open scope", "TargetProp", "A.Example.square", scoped, false},
		{"section opens scope", "TargetProp", "A.foo", "namespace A\nnoncomputable section S\nend S\n" + universe + "end A\n", true},
		{"nested interpolation", "TargetProp", "Example.square", nested, false},
		{"true goal after interpolation", "TargetProp", "Example.square", nested + runfixture.Challenge, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r.P.TargetDecl, r.P.ChallengeDecl = tc.target, tc.decl
			r.P.CanonicalParams = map[string]any{}
			if tc.decl != "" {
				r.P.CanonicalParams["challenge_decl"] = tc.decl
			}
			r.P.ChallengeSHA256 = runfixture.Hash([]byte(tc.source))
			r.Put(t, a.ChallengePath, []byte(tc.source))
			r.WriteProblem(t)
			if _, err := a.LoadProblem(r.Dir); err != nil {
				t.Fatalf("invalid test intake: %v", err)
			}
			if _, err := a.ValidateIntake(r.Dir, r.K.Config.PolicyPath); (err == nil) != tc.valid {
				t.Fatalf("wanted valid=%t, got %v", tc.valid, err)
			}
		})
	}
}
