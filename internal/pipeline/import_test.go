package pipeline

import (
	"bytes"
	"context"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/verifier"
)

func importDestination(t *testing.T, src *runfixture.Run) (*runfixture.Run, ImportOptions, *proof.Budget) {
	t.Helper()
	d := sample(t)
	d.P.RunID = "fresh-destination"
	d.P.ProverFamily, d.P.ProverModel, d.P.ReviewerFamily = src.P.ProverFamily, src.P.ProverModel, src.P.ReviewerFamily
	d.K.Priv, d.K.P = src.K.Priv, src.K.P
	trust := filepath.Dir(src.K.Config.PolicyPath)
	d.K.Config.PolicyPath = filepath.Join(trust, "clearance-policy.json")
	testkeys.Write(t, d.K.Config.PolicyPath, d.K.P)
	d.Rebind(t)
	admit(t, d)
	budget, err := proof.NewBudgetAtDir(t.TempDir())
	must(t, err)
	t.Cleanup(func() { budget.Close() })
	return d, ImportOptions{RunDir: d.Dir, SourceRunDir: src.Dir, TrustDir: trust, LeanRoot: "pinned-lean"}, budget
}

func importVerifier(t *testing.T, d *runfixture.Run, budget *proof.Budget) verifyFunc {
	t.Helper()
	return func(ctx context.Context, o verifier.Options) (verifier.Receipt, error) {
		if o.ChallengePath != d.Path(admission.ChallengePath) || o.SolutionPath == d.Path(solutionDir) || o.TargetDecl != d.P.TargetDecl || o.LeanRoot != "pinned-lean" || o.ReceiptPath != "" ||
			o.Clearance.PolicyPath != d.K.Config.PolicyPath || o.Clearance.ClearancePath != d.Path(admission.ClearancePath) || o.Clearance.ReplayArchive || o.Timeout != 480*time.Second {
			t.Fatal("verification was not bound to the new live admission")
		}
		if string(load(t, filepath.Join(o.SolutionPath, "Main.lean"))) != solution {
			t.Fatal("wrong frozen bytes")
		}
		// The interactive pair plus the import must exhaust all three slots.
		lease, err := budget.AcquireInteractive(ctx)
		must(t, err)
		defer lease.Close()
		wait, cancel := context.WithTimeout(ctx, 20*time.Millisecond)
		defer cancel()
		if p, err := budget.AcquireBatch(wait); !errors.Is(err, context.DeadlineExceeded) {
			if p != nil {
				p.Close()
			}
			t.Fatal("verifier did not hold a batch permit", err)
		}
		v := verified(d)
		v.ElapsedMS = 42
		return v, nil
	}
}

func TestProofImportCompleteBootstrap(t *testing.T) {
	for _, kind := range []string{"sweep", "historical", "external-attestation"} {
		t.Run(kind, func(t *testing.T) {
			t.Parallel() // Every import owns separate source, destination, trust and budget roots.
			var src *runfixture.Run
			path := provenancePath
			if kind == "sweep" {
				src = proofFixture(t)
			} else {
				src = historicalProof(t)
				path = legacyPath
			}
			d, o, b := importDestination(t, src)
			sourcePin := digest(load(t, src.Path(path)))
			if kind == "external-attestation" {
				o.LegacyAttestation = filepath.Join(t.TempDir(), "attestation.json")
				must(t, os.Rename(src.Path(legacyPath), o.LegacyAttestation))
			}
			meta, err := proofImport(t.Context(), o, importVerifier(t, d, b), b)
			must(t, err)
			if meta.Status != proved || meta.WavesUsed != 0 || meta.WallMinutes != 0 || meta.Stage4Mode != "imported_verified" || meta.SimplifyOutcome != "pending" || !slices.Equal(meta.ContributingFamilies, []string{src.P.ProverFamily}) {
				t.Fatal(meta)
			}
			runCheck(t, d, 5, 0, "")
			if string(load(t, d.Path(mainPath))) != solution || artifact[verifier.Receipt](t, d, auditPath).ElapsedMS != 42 {
				t.Fatal("copied old audit or wrong proof")
			}
			if g := artifact[GuardState](t, d, guardPath); g != (GuardState{Status: proved}) {
				t.Fatal(g)
			}
			graph := artifact[proof.ProofGraph](t, d, proofDir+"/proof_graph.json")
			idx, err := graph.ProjectLeanIndex(d.Dir)
			must(t, err)
			if graph.GraphVersion != 1 || graph.CheckpointEvent != "proof_import" || graph.Phase != "verified" || len(graph.Nodes) != 1 || graph.Nodes[0].NodeRevision != 1 || !shaPattern.MatchString(graph.Nodes[0].LeanStatementSHA256) || idx.Sources["Solution/Main.lean"] != solution {
				t.Fatal(graph)
			}
			for _, name := range []string{"falsify_log.jsonl", "obstructions.jsonl"} {
				if len(load(t, d.Path(proofDir+"/"+name))) != 0 {
					t.Fatal("fabricated evidence", name)
				}
			}
			vault, err := proof.VerifyVault(d.Dir, d.P.ChallengeSHA256)
			must(t, err)
			if len(vault.Entries) != 0 {
				t.Fatal("fabricated vault")
			}
			state := artifact[proof.SimplifyState](t, d, proofDir+"/simplify_state.json")
			receipt := artifact[proof.SimplifyReceipt](t, d, proofDir+"/simplify_receipt.json")
			if state.Status != "pending" || state.Attempted || receipt.Outcome != "pending" || receipt.Attempted || receipt.BaselineAuditSHA256 != digest(load(t, d.Path(auditPath))) {
				t.Fatal("simplification was not fresh")
			}
			ledger, err := proof.VerifyRunLedger(d.Dir, d.K.P, d.P.RunID)
			must(t, err)
			if len(ledger) != 1 || ledger[0].SchemaVersion != proof.ImportEventSchema || ledger[0].Seq != 1 || ledger[0].Event != "import_event" || ledger[0].ControllerTabID != "" || ledger[0].Epoch != 0 {
				t.Fatal("fabricated agent history")
			}
			var binding importBinding
			must(t, novelty.Decode([]byte(ledger[0].Role), &binding))
			if binding != (importBinding{src.P.RunID, sourcePin, digest(load(t, src.Path(auditPath))), digest(load(t, d.Path(auditPath)))}) {
				t.Fatal("wrong import bindings")
			}
			p, err := proof.VerifyProvenance(d.Dir, d.K.P)
			must(t, err)
			if !p.Authoritative || p.LedgerHeadSeq != 1 || p.LedgerHeadSHA256 != ledger[0].Digest() || p.RunID != d.P.RunID || p.ChallengeSHA256 != d.P.ChallengeSHA256 {
				t.Fatal(p)
			}
			assertAbsent(t, d.Path("06_paper"), d.Path("07_referee"), d.Path(proofDir+"/.commit_journal.json"), d.Path(proofDir+"/.commit_staged"))
			before := load(t, d.Path(provenancePath))
			if _, err := proofImport(t.Context(), o, forbiddenImport(t), b); err == nil || !bytes.Equal(before, load(t, d.Path(provenancePath))) {
				t.Fatal("import replay replaced a signed generation")
			}
		})
	}
}

func forbiddenImport(t *testing.T) verifyFunc {
	return func(context.Context, verifier.Options) (verifier.Receipt, error) {
		t.Fatal("unauthorized verification")
		return verifier.Receipt{}, proof.ErrInvalid
	}
}

func TestProofImportCanonicalLegacyFamilies(t *testing.T) {
	src := historicalProof(t)
	d, o, b := importDestination(t, src)
	e := artifact[proof.LegacyEnvelope](t, src, legacyPath)
	e.Attestation.SourceContributingFamilies = []string{"openai", "google"}
	sig, err := novelty.SignV3(o.TrustDir, src.K.P, novelty.V4LegacyRunAttestation, e.Attestation)
	must(t, err)
	e.Signature = sig
	testkeys.Write(t, src.Path(legacyPath), e)
	meta, err := proofImport(t.Context(), o, importVerifier(t, d, b), b)
	must(t, err)
	p, err := proof.VerifyProvenance(d.Dir, d.K.P)
	must(t, err)
	want := []string{"google", "openai"}
	if !slices.Equal(meta.ContributingFamilies, want) || !slices.Equal(p.ContributingFamilies, want) {
		t.Fatal("non-canonical imported contributors", meta.ContributingFamilies, p.ContributingFamilies)
	}
}

func TestProofImportRejectSourceBeforeCompute(t *testing.T) {
	for _, kind := range []string{"non-authoritative", "unsigned", "bad-sweep", "bad-ledger", "wrong-challenge", "wrong-run", "wrong-solution", "extra", "alias", "legacy-no-owner", "legacy-wrong-key", "legacy-meta", "legacy-audit", "legacy-guard", "legacy-solution", "legacy-false", "legacy-shrunk", "legacy-v4", "legacy-unbound"} {
		t.Run(kind, func(t *testing.T) {
			t.Parallel()
			var src *runfixture.Run
			if strings.HasPrefix(kind, "legacy-") {
				src = historicalProof(t)
			} else {
				src = sample(t)
				sealFixture(t, src, verified(src), map[string][]byte{"Solution/Main.lean": []byte(solution)}, "", kind != "non-authoritative")
			}
			d, o, b := importDestination(t, src)
			switch kind {
			case "non-authoritative":
				// A correctly signed false generation must not fall back to owner evidence.
				attestFixture(t, src)
				o.LegacyAttestation = src.Path(legacyPath)
			case "unsigned":
				must(t, os.Remove(src.Path(provenancePath)))
			case "bad-sweep":
				e := artifact[proof.ProofEnvelope](t, src, provenancePath)
				e.Signature[0] ^= 1
				testkeys.Write(t, src.Path(provenancePath), e)
			case "bad-ledger":
				src.Put(t, proofDir+"/run_ledger.jsonl", []byte("{}\n"))
			case "wrong-challenge":
				src.Put(t, admission.ChallengePath, []byte(challenge+"-- changed"))
			case "wrong-run":
				src.P.RunID = "other"
				src.WriteProblem(t)
			case "wrong-solution":
				src.Put(t, mainPath, []byte(solution+"-- edited"))
			case "extra":
				src.Put(t, solutionDir+"/Extra.lean", []byte(solution))
			case "alias":
				must(t, os.Link(src.Path(mainPath), filepath.Join(t.TempDir(), "alias")))
			case "legacy-no-owner":
				must(t, os.Remove(src.Path(legacyPath)))
			case "legacy-meta", "legacy-guard", "legacy-audit":
				name := map[string]string{"legacy-meta": metaPath, "legacy-guard": guardPath, "legacy-audit": auditPath}[kind]
				src.Put(t, name, append(load(t, src.Path(name)), '\n'))
			default:
				e := artifact[proof.LegacyEnvelope](t, src, legacyPath)
				switch kind {
				case "legacy-solution":
					e.Attestation.SourceSolutionSHA256 = digest([]byte("wrong"))
				case "legacy-false":
					e.Attestation.SourceAuthoritative = false
				case "legacy-shrunk":
					e.Attestation.SourceContributingFamilies = []string{"openai"}
				case "legacy-v4":
					e.Attestation.LegacyEngineVersion = "0.4.0"
				case "legacy-unbound":
					e.Attestation.RunID = "other"
				}
				var err error
				e.Signature, err = novelty.SignV3(o.TrustDir, src.K.P, novelty.V4LegacyRunAttestation, e.Attestation)
				must(t, err)
				if kind == "legacy-wrong-key" {
					e.Signature[0] ^= 1
				}
				testkeys.Write(t, src.Path(legacyPath), e)
			}
			if _, err := proofImport(t.Context(), o, forbiddenImport(t), b); err == nil {
				t.Fatal("accepted unauthenticated source")
			}
			assertAbsent(t, d.Path(proofDir), d.Path(verifyDir))
		})
	}
}

func TestProofImportFreshAdmissionAndCleanDestination(t *testing.T) {
	for _, kind := range []string{"hold", "expired", "stale-falsification", "reject", "missing-scorecard", "unenrolled", "dirty", "old-audit", "paper", "referee", "alias"} {
		t.Run(kind, func(t *testing.T) {
			t.Parallel()
			src := proofFixture(t)
			d, o, b := importDestination(t, src)
			switch kind {
			case "hold":
				d.P.StructuredCriteria.MathlibReadiness.Score--
				d.WriteProblem(t)
				if s, err := admission.Admit(d.Dir, d.K.Config.PolicyPath); err != nil || s.Verdict != admission.Hold || s.HardFail {
					t.Fatal("not a HOLD", err)
				}
			case "expired":
				d.B.Sweep.CheckedAt = time.Now().UTC().Add(-24 * time.Hour).Format(time.RFC3339)
				d.B.Sweep.TTLHours = 24
				d.B.Vote.CheckedAt = d.B.Sweep.CheckedAt
				d.K.Sign(&d.B)
				testkeys.Write(t, d.Path(admission.ClearancePath), d.B)
			case "stale-falsification":
				d.R.ExecutedAt = time.Now().UTC().Add(-24 * time.Hour).Format(time.RFC3339)
				d.SignReceipt(t)
				admit(t, d)
			case "reject":
				d.R.Signature[0] ^= 1
				testkeys.Write(t, d.Path(admission.ReceiptPath), d.R)
			case "missing-scorecard":
				must(t, os.Remove(d.Path(admission.ScorecardPath)))
			case "unenrolled":
				d.P.ProverFamily, d.P.ProverModel, d.P.ReviewerFamily = "openai", "gpt-6.3-astra-persistent", "google"
				d.Rebind(t)
				admit(t, d)
			case "dirty":
				must(t, os.Mkdir(d.Path(proofDir), 0700))
				d.Put(t, metaPath, []byte("old"))
			case "old-audit":
				must(t, os.Mkdir(d.Path(verifyDir), 0700))
				d.Put(t, auditPath, []byte("old"))
			case "paper":
				must(t, os.Mkdir(d.Path("06_paper"), 0700))
			case "referee":
				must(t, os.Mkdir(d.Path("07_referee"), 0700))
			case "alias":
				must(t, os.Symlink(t.TempDir(), d.Path(proofDir)))
			}
			if _, err := proofImport(t.Context(), o, forbiddenImport(t), b); err == nil {
				t.Fatal("accepted inadmissible import")
			}
			assertAbsent(t, d.Path(provenancePath), d.Path(solutionDir), d.Path(proofDir+"/run_ledger.jsonl"))
		})
	}
}

func TestProofImportRejectVerifierDrift(t *testing.T) {
	for _, kind := range []string{"reject", "kernel", "sandbox", "receipt", "goal", "source", "destination", "guard", "stage-replaced", "missing-key"} {
		t.Run(kind, func(t *testing.T) {
			t.Parallel()
			d, o, b := importDestination(t, proofFixture(t))
			verify := func(_ context.Context, opts verifier.Options) (verifier.Receipt, error) {
				rec := verified(d)
				switch kind {
				case "reject":
					return rec, errors.New("kernel rejected")
				case "kernel":
					rec.LeancheckerPass = false
				case "sandbox":
					rec.SandboxEnforced = false
				case "receipt":
					rec.SolutionFiles[0].SHA256 = digest(nil)
				case "goal":
					rec.ChallengeSHA256 = digest(nil)
				case "source":
					must(t, os.WriteFile(filepath.Join(opts.SolutionPath, "Main.lean"), []byte(solution+"-- changed"), 0600))
				case "destination":
					d.Put(t, admission.ChallengePath, []byte(challenge+"-- changed"))
				case "guard":
					d.Put(t, guardPath, []byte("already started"))
				case "stage-replaced":
					must(t, os.Rename(d.Path(proofDir), d.Path("old")))
					must(t, os.Mkdir(d.Path(proofDir), 0700))
					must(t, os.Rename(d.Path("old/.run_mutation.lock"), d.Path(proofDir+"/.run_mutation.lock")))
				case "missing-key":
					must(t, os.Remove(filepath.Join(o.TrustDir, "keys/sweep.ed25519")))
				}
				return rec, nil
			}
			if _, err := proofImport(t.Context(), o, verify, b); err == nil {
				t.Fatal("published failed verification")
			}
			assertAbsent(t, d.Path(provenancePath), d.Path(solutionDir), d.Path(auditPath), d.Path(proofDir+"/run_ledger.jsonl"))
		})
	}
}

func TestImportGraphPrerequisites(t *testing.T) {
	files := map[string][]byte{
		"Solution/Helper.lean": []byte("namespace Solution.Helper\ntheorem prerequisite : True := trivial\nend Solution.Helper\n"),
		"Solution/Main.lean":   []byte("import Solution.Helper\nnamespace Solution.Main\ntheorem goal : True := Solution.Helper.prerequisite\nend Solution.Main\n"),
	}
	g, err := importGraph(files, "Solution.Main.goal")
	must(t, err)
	if len(g.Nodes) != 2 || !g.Nodes[1].Critical || !slices.Equal(g.Nodes[1].Deps, []string{g.Nodes[0].ID}) || len(g.Nodes[0].Deps) != 0 {
		t.Fatal("not prerequisite directed", g.Nodes)
	}
	for _, n := range g.Nodes {
		if n.NodeRevision != 1 || n.SourceSHA256 != digest(files[n.File]) || !shaPattern.MatchString(n.LeanStatementSHA256) || n.LiveSourcePath != proofDir+"/"+n.File {
			t.Fatal(n)
		}
	}
	if _, err := importGraph(files, "Solution.Main.missing"); err == nil {
		t.Fatal("accepted missing target")
	}
}

func TestProofImportPreservesContributorsAndTraceThroughSimplifyRecovery(t *testing.T) {
	src := familyFixture(t, admission.Moonshot, "openai", "google")
	bindWinningTrace(t, src, "doi:10.1234/one")
	d, o, b := importDestination(t, src)
	meta, err := proofImport(t.Context(), o, importVerifier(t, d, b), b)
	must(t, err)
	if !slices.Equal(meta.ContributingFamilies, []string{"google", "openai"}) || !bytes.Equal(load(t, src.Path(tracePath)), load(t, d.Path(tracePath))) {
		t.Fatal("import laundered contributions")
	}
	runCheck(t, d, 5, 0, "")
	// A crash between launch and the first Tier 1 result takes the real
	// recovery-only path without consulting host tools in offline CI.
	auth := proof.Authority{TrustDir: o.TrustDir, Policy: d.K.P}
	_, err = proof.AppendRunLedger(d.Dir, auth, proof.RunLedgerEntry{RunID: d.P.RunID, Event: "simplify_launch", Role: "compressor"})
	must(t, err)
	receipt, err := proof.Simplify(t.Context(), proof.SimplifyOptions{RunDir: d.Dir, PolicyPath: d.K.Config.PolicyPath, TrustDir: o.TrustDir, FinderFamily: "google", EditorFamily: "openai"})
	must(t, err)
	if receipt.Outcome != "pending" {
		t.Fatal(receipt)
	}
	runCheck(t, d, 5, 0, "")
	p, err := proof.VerifyProvenance(d.Dir, d.K.P)
	must(t, err)
	if !slices.Equal(meta.ContributingFamilies, p.ContributingFamilies) || p.CitationsTraceSHA256 != digest(load(t, d.Path(tracePath))) {
		t.Fatal("lost proof provenance on rollback")
	}
	assertPCBlocked(t, d)
}
