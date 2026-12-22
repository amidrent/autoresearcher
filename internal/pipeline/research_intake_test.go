package pipeline

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"slices"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
)

func researchEvidence(t *testing.T, r *runfixture.Run) ([]byte, []byte) {
	t.Helper()
	m := evidence.Manifest{SchemaVersion: evidence.Schema, Policy: evidence.Policy,
		ProblemSHA256: digest(load(t, r.Path(admission.ProblemPath))), PrivateSourcesUsed: true,
		Sources: []evidence.Source{{Registry: "local_pdf", Title: "Reflexivity of natural numbers",
			CanonicalID: "doi:10.1234/one", SourcePDFSHA256: digest([]byte("one")),
			TotalPhysicalPages: 10, VerifiedPages: []int{2, 8}, Quotes: []evidence.Quote{
				{Kind: "lemma", PhysicalPage: 2, EvidenceQuote: "Lemma 1. The diagonal is reflexive."},
				{Kind: "technique", PhysicalPage: 8, EvidenceQuote: "Proof by induction on the dimension."},
			}}, {Registry: "local_pdf", SourcePDFSHA256: digest([]byte("two")), TotalPhysicalPages: 1,
			VerifiedPages: []int{1}, Quotes: []evidence.Quote{{Kind: "lemma", PhysicalPage: 1, EvidenceQuote: "Lemma 2. The sequence is monotone."}}}}}
	md := m.Markdown()
	m.SourceExtractsSHA256 = digest(md)
	raw, err := novelty.Canonical(m)
	must(t, err)
	r.Put(t, admission.ExtractsPath, md)
	r.Put(t, evidence.Path, raw)
	return md, raw
}

func TestResearchIntakeControllerHandoff(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	r.P.BudgetCap.MaxWaves = 1
	r.WriteProblem(t)
	md, raw := researchEvidence(t, r)
	admit(t, r)
	runCheck(t, r, 3, 0, "")
	if card := artifact[admission.Scorecard](t, r, admission.ScorecardPath); card.SourceExtractsSHA256 != digest(md) {
		t.Fatal("admission did not freeze the research evidence")
	}
	svc := testServices(t, r)
	var roles []string
	svc.actor = func(ctx context.Context, req runnerRequest) ([]byte, error) {
		if !bytes.Equal(req.Evidence[admission.ExtractsPath], md) || !bytes.Equal(req.Evidence[evidence.Path], raw) {
			return nil, fmt.Errorf("%s did not receive frozen sources", req.Role)
		}
		roles = append(roles, req.Role)
		switch req.Role {
		case "strategist":
			return novelty.Canonical(testPlan("blueprint", testBranch("b01", testNode("base", "True"))))
		case "critic":
			return criticPASSReply(ctx, req)
		case "formalizer":
			return []byte(`{}`), nil
		}
		return nil, errors.New("unexpected role")
	}
	_, err := runEngine(t.Context(), proofOptions(r, ""), svc, time.Minute)
	if !errors.Is(err, ErrGuardStop) || !slices.Contains(roles, "strategist") || !slices.Contains(roles, "formalizer") {
		t.Fatal(roles, err)
	}
}

func TestResearchIntakeRejectedBeforeAndBetweenTurns(t *testing.T) {
	r := sample(t)
	moonshot(t, r)
	md, raw := researchEvidence(t, r)
	admit(t, r)
	e := reservedPortfolio(t, r)
	if _, err := e.evidence(); err != nil {
		t.Fatal(err)
	}
	for _, damage := range []string{"empty", "tamper", "invalid-page", "unpaired", "linked", "wrong-problem"} {
		t.Run(damage, func(t *testing.T) {
			problem := load(t, r.Path(admission.ProblemPath))
			switch damage {
			case "empty":
				r.Put(t, admission.ExtractsPath, []byte("\n"))
			case "tamper":
				r.Put(t, admission.ExtractsPath, append(bytes.Clone(md), 'x'))
			case "invalid-page":
				r.Put(t, evidence.Path, bytes.Replace(raw, []byte(`"physical_page":8`), []byte(`"physical_page":2`), 1))
			case "unpaired":
				must(t, os.Remove(r.Path(evidence.Path)))
			case "linked":
				must(t, os.Remove(r.Path(evidence.Path)))
				must(t, os.Symlink("problem.json", r.Path(evidence.Path)))
			case "wrong-problem":
				r.Put(t, admission.ProblemPath, append(bytes.Clone(problem), ' '))
			}
			if _, err := admission.ValidateIntake(r.Dir, r.K.Config.PolicyPath); err == nil {
				t.Fatal("Stage 1 accepted damage")
			}
			if _, err := e.evidence(); err == nil {
				t.Fatal("worker accepted damage")
			}
			if damage == "linked" {
				must(t, os.Remove(r.Path(evidence.Path)))
			}
			r.Put(t, admission.ProblemPath, problem)
			r.Put(t, evidence.Path, raw)
			r.Put(t, admission.ExtractsPath, md)
		})
	}
	// Even replacing BOTH files by otherwise valid legacy evidence after the
	// initial admission must not downgrade a running proof.
	must(t, os.Remove(r.Path(evidence.Path)))
	r.Put(t, admission.ExtractsPath, []byte("Unrelated legacy note."))
	runCheck(t, r, 3, 3, "")
	card, err := admission.Evaluate(r.Dir, r.K.Config.PolicyPath)
	must(t, err)
	if !card.Admitted() || admission.CheckScorecard(r.Dir, card) == nil {
		t.Fatal("valid legacy intake must not match the Stage 0 scorecard")
	}
	if _, err := e.evidence(); !errors.Is(err, evidence.ErrInvalid) {
		t.Fatal(err)
	}
}

func TestResearchIntakeC1VerbatimAndPhysicalPage(t *testing.T) {
	r := sample(t)
	md, _ := researchEvidence(t, r)
	bindings, err := paper.ParseSourceExtracts(md)
	must(t, err)
	id := "doi:10.1234/one"
	b := bindings[id]
	sources := frozenSources(md)
	if len(bindings) != 1 || len(sources) != 1 || b.CanonicalID != id {
		t.Fatal(bindings, sources)
	}
	for _, tc := range []struct {
		page      int
		quote     string
		supported bool
	}{
		{2, "The diagonal is reflexive.", true},
		{8, "Proof by induction on the dimension.", true},
		{8, "The diagonal is reflexive.", false},
		{2, "The sequence is monotone.", false},
		{2, "Reflexivity of natural numbers", false},
		{2, "The diagonal was reflexive.", false},
		{0, "The diagonal is reflexive.", false},
	} {
		c := paper.CitationOccurrenceAudit{PhysicalPage: tc.page, SourcePDFSHA256: b.SourcePDFSHA256, EvidenceQuote: tc.quote}
		if sources[id].supports(b, c) != tc.supported {
			t.Fatal(tc)
		}
		c.SourcePDFSHA256 = digest([]byte("two"))
		if sources[id].supports(b, c) {
			t.Fatal("cross-PDF substitution")
		}
	}
}
