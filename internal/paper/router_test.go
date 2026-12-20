package paper

import (
	"strings"
	"testing"
)

func TestDowngradeOrderAndBudget(t *testing.T) {
	modes := []string{ShortBlueprint, SketchPlusAppendix, FullProof, "unknown", "", "full_proof "}
	for i, from := range modes {
		if got := ModeRank(from); (i < 3 && got != i) || (i >= 3 && got != -1) {
			t.Errorf("rank(%q)=%d", from, got)
		}
		for j, to := range modes {
			for _, count := range []int{-1, 0, 1, 2} {
				want := count == 0 && i < 3 && j < i
				if err := ValidateDowngrade(from, to, count); (err == nil) != want {
					t.Errorf("%q -> %q count %d: %v", from, to, count, err)
				}
			}
		}
	}
}

func TestModeDecisionIdentifiers(t *testing.T) {
	d := ModeDecision{SchemaVersion: ModeDecisionSchema, ProofProfileSHA256: strings.Repeat("a", 64),
		VenueProfile: "formal-math", Family: "google", Model: "router model", SessionID: "s", Rationale: "Explain the reduction.",
		Mode: FullProof, ProofAllocation: ProofAllocation{MainText: []string{"Solution.«main lemma»"}}}
	if err := ValidateModeDecision(d); err != nil {
		t.Fatal(err)
	}
	for _, bad := range []string{"", " x", "x ", "\u00a0x", "x\t1", "x\n1", "x\x001", "x\u200b1", "x\u202e1", "x\xff1"} {
		for field, change := range map[string]func(*ModeDecision){
			"model":       func(x *ModeDecision) { x.Model = bad },
			"session":     func(x *ModeDecision) { x.SessionID = bad },
			"declaration": func(x *ModeDecision) { x.ProofAllocation.MainText = []string{bad} },
		} {
			x := d
			change(&x)
			if err := ValidateModeDecision(x); err == nil {
				t.Errorf("accepted %s %q", field, bad)
			}
		}
	}
}

func TestModeDecision(t *testing.T) {
	hash := strings.Repeat("a", 64)
	d := ModeDecision{SchemaVersion: ModeDecisionSchema, ProofProfileSHA256: hash, VenueProfile: "formal-math", Family: "google", Model: "router", SessionID: "s", Rationale: "Make the reduction explicit.", Mode: FullProof, ProofAllocation: ProofAllocation{MainText: []string{"Solution.goal"}}}
	if err := ValidateModeDecision(d); err != nil {
		t.Fatal(err)
	}
	deepseek := d
	deepseek.Family, deepseek.Model = "deepseek", "deepseek-v4.1-flash"
	if err := ValidateModeDecision(deepseek); err != nil {
		t.Fatal(err)
	}
	for _, change := range []func(*ModeDecision){
		func(x *ModeDecision) { x.Model = "google-ai-ultra/Gemini-Helium" },
		func(x *ModeDecision) { x.SchemaVersion = "" }, func(x *ModeDecision) { x.ProofProfileSHA256 = "bad" },
		func(x *ModeDecision) { x.VenueProfile = "other" }, func(x *ModeDecision) { x.Family = "untrusted" },
		func(x *ModeDecision) { x.SessionID = " s" }, func(x *ModeDecision) { x.Rationale = "  " },
		func(x *ModeDecision) { x.Mode = "other" }, func(x *ModeDecision) { x.C3ReviewSHA256 = hash },
		func(x *ModeDecision) { x.ProofAllocation = ProofAllocation{} }, func(x *ModeDecision) { x.ProofAllocation.Appendix = []string{"X"} },
		func(x *ModeDecision) { x.ProofAllocation.MainText = []string{"X", "X"} },
	} {
		x := d
		change(&x)
		if err := ValidateModeDecision(x); err == nil {
			t.Errorf("accepted %+v", x)
		}
	}
	d.PreviousMode, d.Mode, d.DowngradeCount = FullProof, SketchPlusAppendix, 1
	d.ProofAllocation.Appendix = []string{"Solution.aux"}
	if ValidateModeDecision(d) == nil {
		t.Fatal("unsigned transition references missing")
	}
	d.C3ReviewSHA256, d.PriorModeDecisionSHA256 = hash, hash
	if err := ValidateModeDecision(d); err != nil {
		t.Fatal(err)
	}
	d.Mode, d.ProofAllocation = ShortBlueprint, ProofAllocation{Blueprint: []string{"Solution.goal"}}
	if err := ValidateModeDecision(d); err != nil {
		t.Fatal(err)
	}
	d.DowngradeCount = 2
	if ValidateModeDecision(d) == nil {
		t.Fatal("second veto")
	}
}
