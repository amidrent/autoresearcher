package pipeline

import (
	"bytes"
	"context"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
)

func familyFixture(t *testing.T, mode, prover, strategist string) *runfixture.Run {
	t.Helper()
	r := sample(t)
	if prover == "openai" {
		r.P.ProverFamily, r.P.ProverModel, r.P.ReviewerFamily = "openai", "gpt-6.3-astra-persistent", "google"
	}
	r.Rebind(t)
	if mode == admission.Moonshot {
		admitMoonshot(t, r)
	} else {
		admit(t, r)
	}
	sealFixture(t, r, verified(r), map[string][]byte{"Solution/Main.lean": []byte(solution)}, strategist, true)
	return r
}

func assertPCBlocked(t *testing.T, f *runfixture.Run) {
	t.Helper()
	opts := PaperOptions{RunDir: f.Dir, PolicyPath: f.K.Config.PolicyPath}
	for _, create := range []bool{true, false} {
		if _, close, err := openPaper(t.Context(), opts, create); err == nil || !strings.Contains(err.Error(), "PC family independence") {
			if close != nil {
				close()
			}
			t.Fatalf("expected upfront PC ban, got %v", err)
		}
		assertAbsent(t, f.Path("06_paper"), f.Path("07_referee"))
	}
}

func TestV4ArchiveModeProverStrategistMatrix(t *testing.T) {
	policy := testkeys.New(t).P
	for _, mode := range []string{admission.Standard, admission.Moonshot} {
		for _, prover := range []string{"openai", "google"} {
			for _, strategist := range []string{"", "openai", "google", "anthropic", "carbon", "other"} {
				t.Run(mode+"/"+prover+"/"+strategist, func(t *testing.T) {
					t.Parallel()
					p := admission.Problem{Mode: mode, ProverFamily: prover}
					families, err := verifyProofFamilies(p, strategist, policy)
					cross := mode == admission.Moonshot && prover == "openai" && strategist == "google"
					if !cross && strategist != "" && strategist != prover {
						m := RunMeta{Stage4Mode: "blueprint_portfolio", ProverFamily: prover, StrategistFamily: strategist, ContributingFamilies: []string{prover, strategist}}
						if err == nil || m.checkFamilies(p, policy) == nil {
							t.Fatal("unauthorized family pair")
						}
						return
					}
					must(t, err)
					f := familyFixture(t, mode, prover, strategist)
					runCheck(t, f, 5, 0, "")
					want := []string{prover}
					if cross {
						want = []string{"google", "openai"}
						assertPCBlocked(t, f)
					}
					if !slices.Equal(families, want) || !slices.Equal(checkedProof(t, f).contributingFamilies(), want) {
						t.Fatal(families)
					}
				})
			}
		}
	}
	p := admission.Problem{Mode: admission.Moonshot, ProverFamily: "openai"}
	for _, families := range [][]string{nil, {}, {"openai"}, {"google"}, {"openai", "openai"}, {"google", "openai", "anthropic"}} {
		m := RunMeta{ProverFamily: "openai", StrategistFamily: "google", Stage4Mode: "blueprint_portfolio", ContributingFamilies: families}
		if m.checkFamilies(p, policy) == nil {
			t.Fatal("accepted inconsistent contributors", families)
		}
	}
}

func TestLiveProofMatrixAndArchivalSeparation(t *testing.T) {
	r := sample(t)
	old := r.K.P
	upgradeFixtureV3(t, r)
	policy := r.K.P
	for _, tc := range []struct {
		mode, prover, strategist string
		want                     []string
	}{
		{admission.Standard, "openai", "", []string{"openai"}},
		{admission.Standard, "google", "google", []string{"google"}},
		{admission.Standard, "deepseek", "", []string{"deepseek"}},
		{admission.Standard, "deepseek", "deepseek", []string{"deepseek"}},
		{admission.Standard, "deepseek", "google", nil},
		{admission.Standard, "openai", "deepseek", nil},
		{admission.Standard, "anthropic", "", nil},
		{admission.Moonshot, "openai", "google", []string{"google", "openai"}},
		{admission.Moonshot, "google", "openai", nil},
		{admission.Moonshot, "openai", "", nil},
		{admission.Moonshot, "openai", "openai", nil},
		{admission.Moonshot, "google", "", nil},
		{admission.Moonshot, "deepseek", "", nil},
	} {
		p := admission.Problem{Mode: tc.mode, ProverFamily: tc.prover}
		got, err := liveProofFamilies(p, tc.strategist, policy)
		if (err == nil) != (tc.want != nil) || !slices.Equal(got, tc.want) {
			t.Fatal(tc, got, err)
		}
		if err == nil {
			pc := proof.AvailablePCFamilies(policy, got)
			if len(pc) != 4-len(got) || tc.mode == admission.Moonshot && !slices.Equal(pc, []string{"anthropic", "deepseek"}) {
				t.Fatal("lost independent PC", got, pc)
			}
		}
	}
	p := admission.Problem{Mode: admission.Moonshot, ProverFamily: "openai"}
	if _, err := liveProofFamilies(p, "google", old); err == nil {
		t.Fatal("old policy has only one clean PC family")
	}
	for _, strategist := range []string{"", "google"} {
		if _, err := verifyProofFamilies(p, strategist, old); err != nil {
			t.Fatal("lost archival route", err)
		}
	}
	p.Mode = admission.Standard
	delete(policy.RedTeamPubs, "deepseek")
	delete(policy.RedTeamPubs, "anthropic")
	if _, err := liveProofFamilies(p, "", policy); err == nil {
		t.Fatal("STANDARD with no independent PC")
	}
}

func TestLiveStandardFourFamilyFastPass(t *testing.T) {
	for family, model := range map[string]string{"openai": "gpt-6.3-astra", "google": "gemini-4-neon", "deepseek": deepSeekModel} {
		t.Run(family, func(t *testing.T) {
			r := sample(t)
			upgradeFixtureV3(t, r)
			r.P.ProverFamily, r.P.ProverModel = family, model
			if family == "openai" {
				r.P.ReviewerFamily = "google"
			}
			r.Rebind(t)
			if family != "openai" {
				r.B.Vote.ServedModel = v3OpenAI
				r.K.Sign(&r.B)
				testkeys.Write(t, r.K.Config.ClearancePath, r.B)
			}
			admit(t, r)
			svc := testServices(t, r)
			svc.actor = func(_ context.Context, req runnerRequest) ([]byte, error) {
				if req.Role != "formalizer" || req.Family != family || req.Model != model {
					return nil, errors.New("wrong proof route")
				}
				return []byte(`{}`), os.WriteFile(filepath.Join(req.RWDir, "Main.lean"), []byte(solution), 0600)
			}
			svc.leaf = func(context.Context, proof.ColabOptions, proof.ToolRuntime, string) (waveLeafProver, error) {
				return nil, errors.New("Fast Pass initialized a Colab prover")
			}
			opts := proofOptions(r, "")
			opts.AllowColabProver = true // opt-in must not change Fast Pass
			m, err := runEngine(t.Context(), opts, svc, time.Minute)
			must(t, err)
			if m.Status != proved || !slices.Equal(m.ContributingFamilies, []string{family}) || m.Stage4Mode != fastPass {
				t.Fatal(m)
			}
			p, err := proof.VerifyProvenance(r.Dir, r.K.P)
			must(t, err)
			if p.SchemaVersion != proof.ProofProvenanceSchema || len(proof.AvailablePCFamilies(r.K.P, m.ContributingFamilies)) != 3 {
				t.Fatal(p)
			}
			assertAbsent(t, r.Path(criticReviewDir), r.Path(candidateBlueprintPath), r.Path(colabEgressPath),
				r.Path(proofDir+"/leaf_audits"), r.Path(proofDir+"/.colab_cu_state.json"), r.Path(proofDir+"/.colab_recovery.lock"))
			if len(p.OpenProverModels) != 0 || p.CriticReviewsSHA256 != "" || p.ColabEgressSHA256 != "" {
				t.Fatal("unexpected portfolio attribution in Fast Pass")
			}
			runCheck(t, r, 5, 0, "")
		})
	}
}

func TestReplayLedgerRejectsFastPassPortfolioEvents(t *testing.T) {
	prefix := []proof.RunLedgerEntry{{Event: "contributor_enrolled", Family: "openai"}, {Event: "epoch_reserved", Epoch: 1, Role: fastPass}}
	for _, event := range []string{"worker_launched", "critic_reviewed", "open_prover_attempt", "colab_session_settled"} {
		e := proof.RunLedgerEntry{Event: event, Epoch: 1, ControllerTabID: "ar-leaf-run00001-call0001", Role: "leaf-prover", ArtifactSHA256: digest(nil)}
		if event == "worker_launched" {
			e.Family, e.Role, e.ArtifactSHA256 = "openai", "critic", ""
		}
		if event == "critic_reviewed" {
			e.Family = "openai"
			e.Role = proof.CriticReviewRecord{LineageID: "l01", BranchID: "b01", BlueprintSHA256: digest(nil), Verdict: "PASS"}.LedgerRole()
		}
		if _, err := replayLedger(append(prefix, e)); err == nil {
			t.Fatal("fast pass event", event)
		}
	}
}

func TestV4ProvenanceCannotBeDowngraded(t *testing.T) {
	for _, kind := range []string{"non-authoritative", "stripped", "signature", "ledger", "trace", "meta", "run-id", "symlink"} {
		t.Run(kind, func(t *testing.T) {
			t.Parallel()
			f := familyFixture(t, admission.Moonshot, "openai", "google")
			env := artifact[proof.ProofEnvelope](t, f, provenancePath)
			switch kind {
			case "non-authoritative", "run-id":
				if kind == "non-authoritative" {
					env.Provenance.Authoritative = false
				} else {
					env.Provenance.RunID = "swapped"
				}
				env.Signature = v3Sign(t, f, novelty.V4ProofMeta, env.Provenance)
				testkeys.Write(t, f.Path(provenancePath), env)
			case "stripped":
				must(t, os.Remove(f.Path(provenancePath)))
			case "signature":
				env.Signature[0] ^= 1
				testkeys.Write(t, f.Path(provenancePath), env)
			case "ledger":
				f.Put(t, proofDir+"/run_ledger.jsonl", []byte("{}\n"))
			case "trace":
				f.Put(t, tracePath, []byte(`{}`))
			case "meta":
				m := artifact[RunMeta](t, f, metaPath)
				m.StrategistFamily = ""
				m.ContributingFamilies = []string{"openai"}
				testkeys.Write(t, f.Path(metaPath), m)
			case "symlink":
				must(t, os.Rename(f.Path(provenancePath), f.Path(provenancePath+".real")))
				must(t, os.Symlink("proof_provenance.json.real", f.Path(provenancePath)))
			}
			runCheck(t, f, 5, 4, "")
			runCheck(t, f, 5, 4, archive(t, f, f.P.TargetDecl))
		})
	}
}

func TestV4PCAllRoutesAndV1DistinctFamilies(t *testing.T) {
	f := legacyComplete(t)
	r := checkedArchiveProof(t, f)
	must(t, r.audit())
	must(t, r.paper())
	must(t, r.referee())
	formal := artifact[FormalistAudit](t, f, formalistPath)
	siam := artifact[RefereeAudit](t, f, refereePath)
	siam.RefereeFamily, siam.Model = formal.FormalistFamily, formal.Model
	testkeys.Write(t, f.Path(refereePath), siam)
	if r.referee() == nil {
		t.Fatal("same-family independent sessions passed archival PC")
	}
	r.meta.ContributingFamilies = []string{"google", "openai"}
	if r.independentV1(formal.Review, "openai", load(t, f.Path(formalistReport))) {
		t.Fatal("contributor passed archived formalist gate")
	}
	p := &paperFactory{pcHistory: &pcHistory{run: r}, q: &roundReplay{}}
	if _, family := p.actor(2); family != "" {
		t.Fatal("routed before C1 identity was known")
	}
	p.q.reviews[1] = &pcReview{env: paper.PCReviewEnvelope{Family: "anthropic"}}
	for _, role := range []int{routerRole, drafterRole, 1, 2, 3} {
		if _, family := p.actor(role); family != "" {
			t.Fatalf("routed role %d to %s", role, family)
		}
	}
}

func TestPolicyV3ReplaysWholeHistoricalRun(t *testing.T) {
	h := newOfflinePaper(t)
	// Each of intake, routing and C2 needs a distinct retired model. The L3
	// model is still enrolled for PC in v3, but no longer allowed to vote.
	h.K.P.MaxTTLHours = 18
	h.K.P.AllowedRedTeamFamilies = []string{"anthropic"}
	h.K.P.ModelFamilyMap["legacy-prover"] = "google"
	h.K.P.ModelFamilyMap["legacy-router"] = "openai"
	h.K.P.ModelFamilyMap["legacy-referee"] = "anthropic"
	h.P.ProverModel, h.mode.Model = "legacy-prover", "legacy-router"
	testkeys.Write(t, h.K.Config.PolicyPath, h.K.P)
	h.Rebind(t)
	h.B.Vote.Family, h.B.Vote.ServedModel = "anthropic", v3Anthropic
	h.K.Sign(&h.B)
	testkeys.Write(t, h.K.Config.ClearancePath, h.B)
	admit(t, h.Run)
	h.mutate = func(role string, out *paperResponse) {
		if role == "a_star" {
			var e paper.PCReviewEnvelope
			must(t, novelty.Decode(out.Envelope, &e))
			e.Model = "legacy-referee"
			e.Signature = h.sign(novelty.V3PCReview, e)
			out.Envelope = v3Bytes(t, e)
		}
	}
	h.run(t, paper.ReadyForArXiv, 0)
	manifest := archive(t, h.Run, h.P.TargetDecl)
	runCheck(t, h.Run, 7, 0, manifest)
	card := load(t, h.Path(admission.ScorecardPath))
	upgradeFixtureV3(t, h.Run)
	for stage := 1; stage <= 7; stage++ {
		runCheck(t, h.Run, stage, 0, manifest)
	}
	if !bytes.Equal(card, load(t, h.Path(admission.ScorecardPath))) {
		t.Fatal("archival replay rewrote admission")
	}
	runCheck(t, h.Run, 7, 1, "")
	if _, err := PaperRun(t.Context(), h.opts); err == nil {
		t.Fatal("archived intake authorized live paper work")
	}
	if s, err := admission.EvaluateArchival(h.Dir, h.K.Config.PolicyPath); err != nil || !s.Admitted() {
		t.Fatal("historical intake and clearance must use the same policy", s, err)
	}
	if s, err := admission.Evaluate(h.Dir, h.K.Config.PolicyPath); err != nil || s.SpecIntegrity || s.NoveltyClearance {
		t.Fatal("live admission inherited historical privileges", s, err)
	}
	// Losing the owner gate must prevent even Stage 1 alias resolution.
	runCheck(t, h.Run, 1, 2, archive(t, h.Run, "other"))
	h.B.Vote.Family, h.B.Vote.ServedModel = "deepseek", deepSeekModel
	h.K.Sign(&h.B)
	testkeys.Write(t, h.K.Config.ClearancePath, h.B)
	runCheck(t, h.Run, 7, 2, manifest)
}

func TestPrimaryPCFamilyOrder(t *testing.T) {
	f := sample(t)
	upgradeFixtureV3(t, f)
	p := &paperFactory{pcHistory: &pcHistory{run: &run{policy: f.K.P, problem: f.P}}}
	p.meta.ContributingFamilies = []string{"google", "openai"}
	for _, tc := range []struct{ reviewer, referee, want string }{
		{"anthropic", "deepseek", "anthropic"},
		{"anthropic", "anthropic", "anthropic"},
		{"google", "deepseek", "anthropic"},
		{"google", "anthropic", "deepseek"},
		{"", "google", "deepseek"},
	} {
		p.problem.ReviewerFamily, p.problem.RefereeFamily = tc.reviewer, tc.referee
		for _, role := range []int{routerRole, drafterRole, 1, 3} {
			if _, got := p.actor(role); got != tc.want {
				t.Fatalf("%+v: role %d got %q", tc, role, got)
			}
		}
	}
	p.q = &roundReplay{}
	p.q.reviews[1] = &pcReview{env: paper.PCReviewEnvelope{Family: "anthropic"}}
	p.problem.RefereeFamily = "anthropic"
	if _, got := p.actor(2); got != "deepseek" {
		t.Fatal("C2 did not avoid C1 and both contributors", got)
	}
	// Even an eligible preferred reviewer cannot form a one-family PC.
	p.meta.ContributingFamilies = []string{"google", "openai", "deepseek"}
	p.problem.ReviewerFamily = "anthropic"
	if got := p.primaryPCFamily(); got != "" {
		t.Fatal("single-family PC accepted", got)
	}
}

func TestV4PaperSharedGenerationLease(t *testing.T) {
	f := familyFixture(t, admission.Standard, "google", "")
	opts := PaperOptions{RunDir: f.Dir, PolicyPath: f.K.Config.PolicyPath}
	writer, err := proof.AcquireRunMutationExclusive(f.Dir)
	must(t, err)
	type result struct {
		release func()
		err     error
	}
	done := make(chan result, 1)
	started := make(chan struct{})
	go func() {
		close(started)
		_, release, err := openPaper(t.Context(), opts, true)
		done <- result{release, err}
	}()
	<-started
	select {
	case early := <-done:
		writer.Close()
		if early.release != nil {
			early.release()
		}
		t.Fatal("paper crossed exclusive mutation lock", early.err)
	case <-time.After(50 * time.Millisecond):
	}
	assertAbsent(t, f.Path("06_paper"), f.Path("07_referee"))
	must(t, writer.Close())
	var opened result
	select {
	case opened = <-done:
	case <-time.After(10 * time.Second):
		t.Fatal("paper did not resume")
	}
	must(t, opened.err)
	lock, err := os.Open(f.Path(proofDir + "/.run_mutation.lock"))
	must(t, err)
	defer lock.Close()
	fd := int(lock.Fd())
	if !errors.Is(syscall.Flock(fd, syscall.LOCK_EX|syscall.LOCK_NB), syscall.EWOULDBLOCK) {
		opened.release()
		t.Fatal("paper did not hold shared lease")
	}
	must(t, syscall.Flock(fd, syscall.LOCK_SH|syscall.LOCK_NB))
	opened.release()
	must(t, syscall.Flock(fd, syscall.LOCK_EX|syscall.LOCK_NB))
	must(t, lock.Close())
	_, err = proof.Simplify(t.Context(), proof.SimplifyOptions{RunDir: f.Dir, PolicyPath: f.K.Config.PolicyPath, TrustDir: filepath.Dir(f.K.Config.PolicyPath)})
	if err == nil || !strings.Contains(err.Error(), "06_paper") {
		t.Fatal("writer accepted paper tree", err)
	}
}

func winningTrace(t *testing.T, id string) []byte {
	t.Helper()
	trace := proof.CitationsTrace{SchemaVersion: proof.CitationsTraceSchema, MaxQueries: 2, Entries: []proof.CitationEntry{{
		QueryID: "q-001", BranchID: "b01", Source: "openalex_works", QuerySHA256: digest([]byte("query")), Status: "delivered", Disposition: "used_in_winning_proof",
		CanonicalID: id, CitationKey: "mp001", UsedInWinningProof: true, SecretRedactionChecked: true, ResultSHA256: digest([]byte("result")), TimestampUTC: time.Now().UTC().Format(time.RFC3339Nano),
	}}}
	must(t, trace.Validate())
	return v3Bytes(t, trace)
}

func bindWinningTrace(t *testing.T, f *runfixture.Run, id string) {
	t.Helper()
	raw := winningTrace(t, id)
	f.Put(t, tracePath, raw)
	env := artifact[proof.ProofEnvelope](t, f, provenancePath)
	env.Provenance.CitationsTraceSHA256 = digest(raw)
	env.Signature = v3Sign(t, f, novelty.V4ProofMeta, env.Provenance)
	testkeys.Write(t, f.Path(provenancePath), env)
}

func TestV4WinningCitationThroughPCAndReplay(t *testing.T) {
	h := newOfflinePaper(t)
	bindWinningTrace(t, h.Run, "doi:10.1234/two")
	trace := load(t, h.Path(tracePath))
	h.services.actor = func(ctx context.Context, role, family string, req paperRequest) ([]byte, error) {
		if role != "router" {
			if !bytes.Equal(req.Evidence[tracePath], trace) || !strings.Contains(req.Task, "bibliographic_mention only") {
				t.Fatal("unbound citation evidence", role)
			}
			if role == "drafter" && req.Bindings.(map[string]any)["citations_trace_sha256"] != digest(trace) {
				t.Fatal("unbound drafter trace pin")
			}
			if role != "drafter" && req.Bindings.(paper.ReviewBindingsV2).CitationsTraceSHA256 != digest(trace) {
				t.Fatal("unbound trace pin", role)
			}
		}
		return h.actor(ctx, role, family, req)
	}
	h.run(t, paper.ReadyForArXiv, 0)
	h.put(tracePath, append(trace, '\n'))
	runCheck(t, h.Run, 7, 4, "")
}

func TestV4RefereeWinningCitationRequiresManuscript(t *testing.T) {
	const bib = `@article{one,title={A paper},author={Smith},year=2020,doi={10.1234/one}}`
	for _, tc := range []struct {
		name, tex, refs string
		ok              bool
	}{
		{"cited", `\cite{one}`, bib, true},
		{"uncited", "An uncited work.", bib, false},
		{"comment", `% \cite{one}`, bib, false},
		{"nocite", `\nocite{one}`, bib, false},
		{"wrong-id", `\cite{one}`, strings.Replace(bib, "/one", "/wrong", 1), false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := &sealedPaper{trace: winningTrace(t, "https://doi.org/10.1234/one"), refs: []byte(tc.refs), tex: []byte(tc.tex)}
			s.bindings.CitationsTraceSHA256 = digest(s.trace)
			s.bib.Entries = map[string]paper.BibEntryResult{"one": {BibKey: "one", Verified: true, CanonicalID: "doi:10.1234/one", Title: "A paper"}}
			s.bib.Occurrences, _ = paper.ExtractCitations(tc.tex)
			a := paper.StatementAudit{Verdict: "APPROVE"}
			for _, occ := range s.bib.Occurrences {
				a.CitationSemantics = append(a.CitationSemantics, paper.CitationOccurrenceAudit{FindingID: "C1-CITE-" + occ.OccurrenceID, OccurrenceID: occ.OccurrenceID, BibKey: occ.BibKey, TeXLine: occ.TeXLine, ClaimedFact: "Published", CitationRole: "bibliographic_mention", EvidenceQuote: "A paper", SemanticStatus: "verified"})
			}
			v := &pcReview{findings: map[string]finding{}}
			if err := v.checkCitations(s, a); (err == nil) != tc.ok {
				t.Fatal("winning manuscript enforcement", err)
			}
			if tc.ok {
				a.CitationSemantics[0].CitationRole = "mathematical_claim"
				v.findings = map[string]finding{}
				if err := v.checkCitations(s, a); err == nil || !strings.Contains(err.Error(), "bib_key-bound source") {
					t.Fatal("unfrozen mathematical claim passed", err)
				}
			}
		})
	}
}
