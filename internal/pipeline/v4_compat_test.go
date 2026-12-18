package pipeline

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/proof"
)

func TestV4HistoricalAuthorityOnlyInArchive(t *testing.T) {
	for _, version := range []string{"v0.2.0", "v0.3.0"} {
		t.Run(version, func(t *testing.T) {
			t.Parallel()
			r := legacyComplete(t)
			manifest := archive(t, r, r.P.TargetDecl)
			a := artifact[proof.LegacyEnvelope](t, r, legacyPath)
			a.Attestation.LegacyEngineVersion = version
			a.Signature = v3Sign(t, r, novelty.V4LegacyRunAttestation, a.Attestation)
			testkeys.Write(t, r.Path(legacyPath), a)
			runCheck(t, r, 5, 4, "")
			runCheck(t, r, 7, 0, manifest)
			external := filepath.Join(t.TempDir(), "attestation.json")
			must(t, os.Rename(r.Path(legacyPath), external))
			runCheck(t, r, 5, 4, manifest)
			o := CheckOptions{RunDir: r.Dir, PolicyPath: r.K.Config.PolicyPath, ArchiveManifest: manifest, LegacyAttestation: external, ThroughStage: 7}
			out, err := Check(t.Context(), o)
			if err != nil || out.Status != "PASS" || out.Mode != "archival" {
				t.Fatal(out, err)
			}
			o.ArchiveManifest = ""
			if _, err := Check(t.Context(), o); err == nil {
				t.Fatal("legacy authority opened a live handoff")
			}
			o.ArchiveManifest = manifest
			a.Signature[0] ^= 1
			testkeys.Write(t, external, a)
			if out, err = Check(t.Context(), o); err == nil || out.FailedStage != 4 {
				t.Fatal("forged legacy evidence", out, err)
			}
		})
	}
}

func TestV4StrippedTwoFamilyProofCannotBorrowAttestation(t *testing.T) {
	t.Parallel()
	r := familyFixture(t, admission.Moonshot, "openai", "google")
	manifest := archive(t, r, r.P.TargetDecl)
	runCheck(t, r, 5, 0, "")
	runCheck(t, r, 5, 0, manifest)
	// One and the same trust policy, run ID, challenge, solution and prover.
	// Owner attestation pins an actual older generation, not just a target.
	old := historicalProof(t)
	old.P.ProverFamily = r.P.ProverFamily
	old.K = r.K
	testkeys.Write(t, old.Path(metaPath), RunMeta{ProverFamily: r.P.ProverFamily, WavesUsed: 1, WallMinutes: 1, Status: proved})
	attestFixture(t, old)
	r.Put(t, legacyPath, load(t, old.Path(legacyPath)))
	must(t, os.Remove(r.Path(provenancePath)))
	runCheck(t, r, 5, 4, "")
	runCheck(t, r, 5, 4, manifest)
	for _, name := range []string{ledgerPath, graphPath, falsifyPath, obstructionPath, vaultPath, simplifyPath, proofDir + "/simplify_state.json"} {
		must(t, os.Remove(r.Path(name)))
	}
	testkeys.Write(t, r.Path(metaPath), RunMeta{ProverFamily: r.P.ProverFamily, WavesUsed: 1, WallMinutes: 1, Status: proved})
	// Attacker has even removed all v4-only metadata. Identical challenge
	// membership and a valid owner signature still cannot cover this audit.
	runCheck(t, r, 5, 4, "")
	runCheck(t, r, 5, 4, manifest)
	r.Put(t, guardPath, load(t, old.Path(guardPath)))
	different := verified(r)
	different.ElapsedMS = 33
	testkeys.Write(t, r.Path(auditPath), different)
	runCheck(t, r, 5, 4, manifest)
}

func TestV4CheckHoldsSharedLeaseAndReadsImmutableArchive(t *testing.T) {
	r := proofFixture(t)
	admit(t, r)
	writer, err := proof.AcquireRunMutationExclusive(r.Dir)
	must(t, err)
	started := make(chan struct{})
	finished := make(chan error, 1)
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()
	go func() {
		close(started)
		_, err := Check(ctx, CheckOptions{RunDir: r.Dir, PolicyPath: r.K.Config.PolicyPath, ThroughStage: 5})
		finished <- err
	}()
	<-started
	select {
	case early := <-finished:
		writer.Close()
		t.Fatal("reader passed writer", early)
	case <-time.After(100 * time.Millisecond):
	}
	must(t, writer.Close())
	select {
	case err := <-finished:
		must(t, err)
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
	legacy := legacyComplete(t)
	must(t, os.Chmod(legacy.Path(proofDir), 0555))
	defer os.Chmod(legacy.Path(proofDir), 0700)
	runCheck(t, legacy, 7, 0, archive(t, legacy, legacy.P.TargetDecl))
	assertAbsent(t, legacy.Path(proofDir+"/.run_mutation.lock"))
}

func TestV4RejectSignedStaleObstructionRevision(t *testing.T) {
	for _, status := range []string{"falsified", "pruned"} {
		t.Run(status, func(t *testing.T) {
			t.Parallel()
			r := proofFixture(t)
			admit(t, r)
			n := testNode("bad", "∀ (x : ℕ), x < 0")
			ref := plannedCheck("b01", n)
			_, err := fixtureCheck(t.Context(), r.Dir, "b01", ref)
			must(t, err)
			g := artifact[proof.ProofGraph](t, r, graphPath)
			node := plannedNode("b01", n)
			node.Status = status
			node.ParentNodeID = ""
			node.ObstructionIDs = []string{"refuted-b01:bad-1"}
			g.Nodes = append(g.Nodes, node)
			bind := func() {
				must(t, g.Validate())
				testkeys.Write(t, r.Path(graphPath), g)
				rebindProof(t, r, func(p *proof.ProofProvenance) {
					p.ProofGraphSHA256 = digest(load(t, r.Path(graphPath)))
					p.ObstructionsSHA256 = digest(load(t, r.Path(obstructionPath)))
					p.FalsifyLogSHA256 = digest(load(t, r.Path(falsifyPath)))
				})
				_, err := proof.VerifyProvenance(r.Dir, r.K.P)
				must(t, err)
			}
			bind()
			runCheck(t, r, 5, 0, "")
			// A second authenticated screen for the exact same proposition is
			// insufficient: the graph still points at revision one's obstruction.
			ref.NodeRevision++
			_, err = fixtureCheck(t.Context(), r.Dir, "b01", ref)
			must(t, err)
			g.Nodes[len(g.Nodes)-1].NodeRevision++
			bind()
			expectV3(t, r, 4, "stale obstruction revision")
			g.Nodes[len(g.Nodes)-1].ObstructionIDs = []string{"refuted-b01:bad-2"}
			bind()
			runCheck(t, r, 5, 0, "")
			g.Nodes[len(g.Nodes)-1].LeanStatementSHA256 = digest([]byte("False"))
			bind()
			expectV3(t, r, 4, "missing exact node screen")
		})
	}
}

func TestV4CheckLedgerSuffixAndSummary(t *testing.T) {
	for _, kind := range []string{"post-head-launch", "extra-contributor", "epoch-count", "summary", "signed-cycle", "barrier-count"} {
		t.Run(kind, func(t *testing.T) {
			t.Parallel()
			r := sample(t)
			admit(t, r)
			if kind == "barrier-count" {
				stoppedFixture(t, r)
			} else {
				sealFixture(t, r, verified(r), map[string][]byte{"Solution/Main.lean": []byte(solution)}, "", true)
			}
			runCheck(t, r, 4, 0, "")
			auth := proof.Authority{TrustDir: filepath.Dir(r.K.Config.PolicyPath), Policy: r.K.P}
			switch kind {
			case "post-head-launch", "extra-contributor", "epoch-count":
				event := proof.RunLedgerEntry{RunID: r.P.RunID, Event: "worker_launched", Family: r.P.ProverFamily, Epoch: 1, ControllerTabID: "ar-proof-other"}
				if kind == "extra-contributor" {
					event.Family = "openai"
				}
				if kind == "epoch-count" {
					event = proof.RunLedgerEntry{RunID: r.P.RunID, Event: "epoch_reserved", Epoch: 2}
				}
				last, err := proof.AppendRunLedger(r.Dir, auth, event)
				must(t, err)
				if kind != "post-head-launch" {
					rebindProof(t, r, func(p *proof.ProofProvenance) { p.LedgerHeadSeq, p.LedgerHeadSHA256 = last.Seq, last.Digest() })
				}
			case "summary", "signed-cycle":
				g := artifact[proof.ProofGraph](t, r, graphPath)
				if kind == "summary" {
					extra := g.Nodes[0]
					extra.ID = "duplicate"
					g.Nodes = append(g.Nodes, extra)
				} else {
					g.Nodes[0].Deps = []string{g.Nodes[0].ID}
				}
				testkeys.Write(t, r.Path(graphPath), g)
				rebindProof(t, r, func(p *proof.ProofProvenance) { p.ProofGraphSHA256 = digest(load(t, r.Path(graphPath))) })
			case "barrier-count":
				body := strings.Replace(string(load(t, r.Path(barrierPath))), "nodes: 1;", "nodes: 2;", 1)
				r.Put(t, barrierPath, []byte(body))
				rebindProof(t, r, func(p *proof.ProofProvenance) { p.BarrierReportSHA256 = digest([]byte(body)) })
			}
			runCheck(t, r, 4, 4, "")
			runCheck(t, r, 4, 4, archive(t, r, r.P.TargetDecl))
		})
	}
}

func TestV4RejectMissingAndUnsafeGenerationLock(t *testing.T) {
	r := proofFixture(t)
	admit(t, r)
	name := r.Path(proofDir + "/.run_mutation.lock")
	must(t, os.Remove(name))
	must(t, os.Symlink("missing", name))
	got, err := Check(t.Context(), CheckOptions{RunDir: r.Dir, PolicyPath: r.K.Config.PolicyPath, ThroughStage: 5})
	if got.FailedStage != 4 || !errors.Is(err, proof.ErrUnsafePath) {
		t.Fatal(got, err)
	}
}
