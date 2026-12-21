package proof

import (
	"testing"

	"autoresearcher/internal/novelty"
)

// wave2CrashFixture commits a Wave-1 exhausted or split binding, reserves Wave 2,
// publishes Wave 2's review for the same active lineage, and leaves the Wave-1
// blueprint snapshot in place as if the process crashed before commitPlan.
func wave2CrashFixture(t *testing.T, binding string) *portfolioFixture {
	return wave2CrashFixtureBranch(t, binding, "")
}

func wave2CrashFixtureBranch(t *testing.T, binding, wave2Branch string) *portfolioFixture {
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
	wave := b
	if wave2Branch != "" {
		wave.BranchID = wave2Branch
	}
	f.review(t, wave, 2, 0, "PASS")
	return f
}

func directWave1Fixture(t *testing.T, wave2Branch string) *portfolioFixture {
	t.Helper()
	f := newPortfolioFixture(t)
	b := criticBranch()
	b.CriticReviewSHA256 = f.review(t, b, 1, 0, "PASS")
	f.publishPlan(t, b)
	f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 2, Role: "blueprint_portfolio"})
	wave := b
	wave.BranchID = wave2Branch
	f.review(t, wave, 2, 0, "PASS")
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

func TestCommittedCriticSnapshotInterruptedWave2SwapCrash(t *testing.T) {
	for _, binding := range []string{"exhausted", "split"} {
		t.Run(binding, func(t *testing.T) {
			f := wave2CrashFixtureBranch(t, binding, "b03")
			must(t, f.stop(t, "interrupted", 2, nil))
			if _, err := VerifyProvenance(f.root, f.auth.Policy); err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestCommittedDirectCriticSnapshotWave2CrashInterrupted(t *testing.T) {
	for _, wave2Branch := range []string{"b01", "b03"} {
		t.Run(wave2Branch, func(t *testing.T) {
			f := directWave1Fixture(t, wave2Branch)
			must(t, f.stop(t, "interrupted", 2, nil))
			if _, err := VerifyProvenance(f.root, f.auth.Policy); err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestCommittedDirectCriticSnapshotRejectsStaleWave1(t *testing.T) {
	for _, wave2Branch := range []string{"b01", "b03"} {
		t.Run("wave2_"+wave2Branch, func(t *testing.T) {
			t.Run("budget_exhausted", func(t *testing.T) {
				f := directWave1Fixture(t, wave2Branch)
				requireUnboundBranch(t, f.stop(t, "budget_exhausted", 2, nil))
			})
			t.Run("proved", func(t *testing.T) {
				f := directWave1Fixture(t, wave2Branch)
				var meta generationMeta
				must(t, novelty.Decode(f.g.RunMeta, &meta))
				meta.WavesUsed = 2
				f.g.RunMeta = canonical(t, meta)
				f.g.GuardState = canonical(t, generationGuard{WavesCompleted: 2, Status: "proved"})
				requireUnboundBranch(t, CommitGeneration(f.root, f.auth, f.g))
			})
			t.Run("wave3_stale", func(t *testing.T) {
				f := directWave1Fixture(t, wave2Branch)
				f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 3, Role: "blueprint_portfolio"})
				requireUnboundBranch(t, f.stop(t, "interrupted", 3, nil))
			})
		})
	}
}

func TestCommittedCriticSnapshotRejectsStaleWave1AfterWave2(t *testing.T) {
	for _, binding := range []string{"exhausted", "split"} {
		for _, wave2Branch := range []string{"b01", "b03"} {
			t.Run(binding+"/"+wave2Branch, func(t *testing.T) {
				f := wave2CrashFixtureBranch(t, binding, wave2Branch)
				f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 3, Role: "blueprint_portfolio"})
				requireUnboundBranch(t, f.stop(t, "interrupted", 3, nil))
			})
		}
	}
}

func TestCommittedCriticSnapshotInterruptedRequiresImmediatelyPrecedingWave(t *testing.T) {
	t.Run("stale_wave1_l02_after_wave3_review", func(t *testing.T) {
		f := newPortfolioFixture(t)
		l02 := criticBranch()
		l02.BranchID, l02.LineageID = "b02", "l02"
		r1 := f.review(t, l02, 1, 0, "PASS")
		l02.CriticReviewSHA256 = r1
		l01 := criticBranch()
		f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 2, Role: "blueprint_portfolio"})
		f.review(t, l01, 2, 0, "PASS")
		f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 3, Role: "blueprint_portfolio"})
		f.review(t, l02, 3, 0, "PASS")
		f.publishPlan(t, l02)
		requireUnboundBranch(t, f.stop(t, "interrupted", 3, nil))
	})
	t.Run("wave2_committed_l01_accepted", func(t *testing.T) {
		f := newPortfolioFixture(t)
		l02 := criticBranch()
		l02.BranchID, l02.LineageID = "b02", "l02"
		f.review(t, l02, 1, 0, "PASS")
		f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 2, Role: "blueprint_portfolio"})
		l01 := criticBranch()
		r2 := f.review(t, l01, 2, 0, "PASS")
		l01.CriticReviewSHA256 = r2
		f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 3, Role: "blueprint_portfolio"})
		f.review(t, l02, 3, 0, "PASS")
		f.publishPlan(t, l01)
		must(t, f.stop(t, "interrupted", 3, nil))
		if _, err := VerifyProvenance(f.root, f.auth.Policy); err != nil {
			t.Fatal(err)
		}
	})
	t.Run("wave2_crash_wave1_preceding_wave_accepted", func(t *testing.T) {
		f := newPortfolioFixture(t)
		l02 := criticBranch()
		l02.BranchID, l02.LineageID = "b02", "l02"
		r1 := f.review(t, l02, 1, 0, "PASS")
		l02.CriticReviewSHA256 = r1
		f.event(t, RunLedgerEntry{Event: "epoch_reserved", Epoch: 2, Role: "blueprint_portfolio"})
		f.review(t, l02, 2, 0, "PASS")
		f.publishPlan(t, l02)
		must(t, f.stop(t, "interrupted", 2, nil))
		if _, err := VerifyProvenance(f.root, f.auth.Policy); err != nil {
			t.Fatal(err)
		}
	})
}
