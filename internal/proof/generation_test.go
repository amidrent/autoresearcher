package proof

import (
	"testing"

	"autoresearcher/internal/novelty"
)

// wave2CrashFixture commits a Wave-1 exhausted or split binding, reserves Wave 2,
// publishes Wave 2's review for the same active lineage, and leaves the Wave-1
// blueprint snapshot in place as if the process crashed before commitPlan.
func wave2CrashFixture(t *testing.T, binding string) *portfolioFixture {
	t.Helper()
	f := newPortfolioFixture(t)
	b := criticBranch()
	f.review(t, b, 1, 0, "REVISE_SKETCH")
	r1 := f.review(t, b, 1, 1, "CONDITION_DEFECT")
	if binding == "exhausted" {
		b.LineageExhausted, b.ExhaustedPriorCriticSHA256 = true, r1
	} else {
		b.SplitParentCriticSHA256 = r1
	}
	f.publishPlan(t, b)
	f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 2, Role: "blueprint_portfolio"})
	f.review(t, b, 2, 0, "PASS")
	return f
}

func TestCommittedCriticSnapshotInterruptedWave2Crash(t *testing.T) {
	for _, binding := range []string{"exhausted", "split"} {
		t.Run(binding+"/interrupted", func(t *testing.T) {
			f := wave2CrashFixture(t, binding)
			must(t, f.stop(t, "interrupted", 2, nil))
			if _, err := VerifyProvenance(f.root, f.auth.Policy); err != nil {
				t.Fatal(err)
			}
		})
		t.Run(binding+"/budget_exhausted", func(t *testing.T) {
			f := wave2CrashFixture(t, binding)
			requireUnboundBranch(t, f.stop(t, "budget_exhausted", 2, nil))
		})
		t.Run(binding+"/proved", func(t *testing.T) {
			f := wave2CrashFixture(t, binding)
			var meta generationMeta
			must(t, novelty.Decode(f.g.RunMeta, &meta))
			meta.WavesUsed = 2
			f.g.RunMeta = canonical(t, meta)
			f.g.GuardState = canonical(t, generationGuard{WavesCompleted: 2, Status: "proved"})
			requireUnboundBranch(t, CommitGeneration(f.root, f.auth, f.g))
		})
	}
}

func TestCommittedCriticSnapshotRejectsStaleWave1AfterWave2(t *testing.T) {
	for _, binding := range []string{"exhausted", "split"} {
		t.Run(binding, func(t *testing.T) {
			f := wave2CrashFixture(t, binding)
			f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 3, Role: "blueprint_portfolio"})
			requireUnboundBranch(t, f.stop(t, "interrupted", 3, nil))
		})
	}
}
