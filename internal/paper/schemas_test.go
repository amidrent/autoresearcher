package paper

import (
	"bytes"
	"encoding/json"
	"reflect"
	"testing"

	"autoresearcher/internal/novelty"
)

func TestCanonicalDTOs(t *testing.T) {
	for _, dto := range []any{
		ProofProfile{}, DeclarationCounts{}, DAGMetrics{}, TacticMetrics{}, DecisionBreakdown{}, LeanDecl{},
		ModeDecision{}, ProofAllocation{}, ModeDecisionEnvelope{},
		BibVerification{}, BibEntryResult{}, ExtractSourceBinding{}, CitationOccurrence{},
		PDFVisualLint{}, PageRender{}, Contour0Finding{}, BuildMetaV2{}, FigureInput{}, TableCheckV2{},
		Contour0Receipt{}, TableReplayRecord{}, Contour0Envelope{}, ReviewBindingsV2{}, PriorFindingResolution{},
		StatementAudit{}, StatementAuditEntry{}, CitationOccurrenceAudit{}, PageVisualCheck{},
		AStarFinding{}, AStarAudit{}, EditorFinding{}, EditorAudit{}, PCReviewEnvelope{},
		RebuttalDelta{}, RebuttalDeltaEntry{}, Contour0AttemptReceipt{}, RoundCheckpoint{}, RoundReceipt{},
		PCDecision{}, PaperState{}, OwnerOverride{}, OverriddenFinding{}, OwnerOverrideEnvelope{},
	} {
		typ := reflect.TypeOf(dto)
		t.Run(typ.Name(), func(t *testing.T) {
			raw, err := novelty.Canonical(dto)
			if err != nil {
				t.Fatal(err)
			}
			out := reflect.New(typ).Interface()
			if err := novelty.Decode(raw, out); err != nil {
				t.Fatal(err)
			}
			again, err := novelty.Canonical(out)
			if err != nil || !bytes.Equal(raw, again) {
				t.Fatalf("lossy round trip: %s -> %s (%v)", raw, again, err)
			}
			var fields map[string]json.RawMessage
			if err := json.Unmarshal(raw, &fields); err != nil {
				t.Fatal(err)
			}
			for i := range typ.NumField() {
				key := typ.Field(i).Tag.Get("json")
				if typ == reflect.TypeOf(ReviewBindingsV2{}) && key == "citations_trace_sha256,omitzero" {
					if _, ok := fields["citations_trace_sha256"]; ok {
						t.Fatal("empty citation pin changed historical v2 signatures")
					}
					continue
				}
				if _, ok := fields[key]; !ok {
					t.Errorf("absent or optional field %q", key)
				}
			}
		})
	}
}

func TestReviewCitationPin(t *testing.T) {
	want := ReviewBindingsV2{CitationsTraceSHA256: sumBytes([]byte("trace"))}
	raw, err := novelty.Canonical(want)
	var got ReviewBindingsV2
	if err != nil || !bytes.Contains(raw, []byte(`"citations_trace_sha256":"`+want.CitationsTraceSHA256+`"`)) || novelty.Decode(raw, &got) != nil || got != want {
		t.Fatal("review did not bind the exact trace", err)
	}
	if novelty.Decode(bytes.Replace(raw, []byte(want.CitationsTraceSHA256), nil, 1), &ReviewBindingsV2{}) == nil {
		t.Fatal("explicit empty trace pin accepted")
	}
}

func TestMissingZeroesAndUnknownMembersRejected(t *testing.T) {
	raw, err := novelty.Canonical(PCDecision{SchemaVersion: PCDecisionSchema, UnexecutedContours: []int{1, 2, 3}})
	if err != nil {
		t.Fatal(err)
	}
	for _, mutation := range [][2]string{
		{`"waivable":false`, `"waivable":null`},
		{`"rejected_at_contour":0,`, ``},
		{`"waivable":false`, `"waivable":false,"waivable":true`},
		{`"waivable":false`, `"waivable":false,"extra":true`},
	} {
		bad := bytes.Replace(raw, []byte(mutation[0]), []byte(mutation[1]), 1)
		if bytes.Equal(bad, raw) || novelty.Decode(bad, &PCDecision{}) == nil {
			t.Errorf("invalid control %s", bad)
		}
	}
	// The checker compares bindings by value, including the two history pins.
	if (ReviewBindingsV2{}) == (ReviewBindingsV2{PriorRebuttalDeltaSHA256: "different"}) {
		t.Fatal("unbound history")
	}
}
