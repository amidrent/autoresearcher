package cli

import (
	"bytes"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/proof"
)

func midproofCLI(t *testing.T) (*runfixture.Run, []string, *int, runConfig) {
	t.Helper()
	r := runfixture.New(t)
	if err := os.Chmod(filepath.Dir(r.K.Config.PolicyPath), 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(r.Path("04_proof"), 0700); err != nil {
		t.Fatal(err)
	}
	turn, err := proof.BeginStrategistTurn(r.Dir)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		if err := turn.Close(); err != nil {
			t.Error(err)
		}
	})
	args := []string{"--run-dir", r.Dir, "--clearance-policy", r.K.Config.PolicyPath, "--branch-id", "b02", "--query", "Nat", "--max-queries", "2", "--top-k", "3", "--strategist-token-file", turn.TokenFile()}
	calls := new(int)
	cfg := runConfig{stdout: new(bytes.Buffer), stderr: io.Discard, transport: rtFunc(func(req *http.Request) (*http.Response, error) {
		(*calls)++
		body := `{"hits":[{"name":"Nat.succ","module":"Mathlib.Data.Nat.Basic","type":"Nat → Nat"}]}`
		switch req.URL.Host {
		case "loogle.lean-lang.org":
			if req.URL.Query().Get("q") != "Nat" {
				t.Fatal("query changed")
			}
		case "api.github.com":
			if req.URL.Query().Get("per_page") != "3" || req.Header.Get("Authorization") != "Bearer fixture-gh-value" {
				t.Fatal("missing credential or limit")
			}
			body = `{"total_count":101,"incomplete_results":false,"items":[]}`
		default:
			t.Fatalf("unexpected dispatch to %s", req.URL.Host)
		}
		return &http.Response{StatusCode: 200, Header: http.Header{"Content-Type": {"application/json"}}, Body: io.NopCloser(strings.NewReader(body))}, nil
	})}
	return r, args, calls, cfg
}

func TestMidproofLookupCLI(t *testing.T) {
	t.Parallel()
	r, args, calls, cfg := midproofCLI(t)
	if card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath); err != nil || !card.Admitted() {
		t.Fatal(err)
	}
	code, err := cmdMidproofLookup(t.Context(), append(args, "--source", "loogle_mathlib4", "--json"), cfg)
	var refs proof.RetrievedRefs
	out := cfg.stdout.(*bytes.Buffer)
	if code != 0 || err != nil || *calls != 1 || novelty.Decode(out.Bytes(), &refs) != nil || refs.QueryID != "q-001" || len(refs.Hits) != 1 || !refs.SecretRedactionChecked {
		t.Fatal("loogle lookup failed", code, err)
	}
	out.Reset()
	keyed := append(args, "--source", "github_code", "--credentials-env", registryFile(t, registryEnv))
	code, err = cmdMidproofLookup(t.Context(), keyed, cfg)
	if code != 0 || err != nil || *calls != 2 || !strings.Contains(out.String(), "04_proof/retrieved_refs/q-002.json") {
		t.Fatal("keyed lookup failed", code, err)
	}
	raw, err := os.ReadFile(r.Path("04_proof/citations_trace.json"))
	var trace proof.CitationsTrace
	if err != nil || proof.Decode(raw, &trace) != nil || trace.MaxQueries != 2 || len(trace.Entries) != 2 || trace.Entries[0].BranchID != "b02" {
		t.Fatal("wrong trace", err)
	}
}

func TestMidproofLookupCLIClosedFlagsAndKeys(t *testing.T) {
	t.Parallel()
	r, args, calls, cfg := midproofCLI(t)
	if _, err := admission.Admit(r.Dir, r.K.Config.PolicyPath); err != nil {
		t.Fatal(err)
	}
	withoutToken := append([]string{}, args[:len(args)-2]...)
	if code, err := cmdMidproofLookup(t.Context(), append(withoutToken, "--source", "loogle_mathlib4"), cfg); code != 2 || err == nil {
		t.Fatal("missing Strategist file accepted")
	}
	for _, extra := range [][]string{
		{}, {"--source", "unlisted"}, {"--source", "semantic_scholar"},
		{"--source", "openalex_works"}, {"--source", "github_code"}, {"--source", "formal_conjectures"},
		{"--source", "github_code", "--credentials-env", registryFile(t, "OPENALEX_API_KEY=fixture-oa-value\n")},
		{"--source", "loogle_mathlib4", "--credentials-env", r.Path(admission.ProblemPath)},
		{"--source", "loogle_mathlib4", "--archive-manifest", "old"}, {"--source", "arxiv_api", "--now", "0"},
		{"--source", "arxiv_api", "--top-k", "16"}, {"--source", "arxiv_api", "--max-queries", "13"},
		{"--source", "arxiv_api", "--max-queries", "0"}, {"--source", "arxiv_api", "--branch-id", "../b01"},
	} {
		if code, err := cmdMidproofLookup(t.Context(), append(args, extra...), cfg); code != 2 || err == nil || *calls != 0 {
			t.Fatal("accepted invalid arguments", code, err)
		}
	}
	if _, err := os.Stat(r.Path("04_proof/.midproof.lock")); !os.IsNotExist(err) {
		t.Fatal("flag or credential failure changed run")
	}
}

func TestMidproofLookupCLILiveAdmission(t *testing.T) {
	t.Parallel()
	for _, kind := range []string{"no-admit", "stale-scorecard", "hold", "hard-fail", "expired", "stale-falsify", "changed-challenge"} {
		t.Run(kind, func(t *testing.T) {
			r, args, calls, cfg := midproofCLI(t)
			if kind != "no-admit" {
				if card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath); err != nil || !card.Admitted() {
					t.Fatal("positive control failed", err)
				}
			}
			switch kind {
			case "stale-scorecard":
				r.P.TargetVenue = "another venue"
				r.WriteProblem(t)
			case "hold":
				r.P.StructuredCriteria.PublicationFit.Score = 2
				r.WriteProblem(t)
				if card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath); err != nil || card.Verdict != admission.Hold || card.HardFail {
					t.Fatal("expected non-hard-fail HOLD", err)
				}
			case "hard-fail":
				r.R.Signature[0] ^= 1
				testkeys.Write(t, r.Path(admission.ReceiptPath), r.R)
			case "expired":
				past := time.Now().UTC().Add(-24 * time.Hour).Format(time.RFC3339)
				r.B.Sweep.TTLHours = 24
				r.B.Sweep.CheckedAt, r.B.Vote.CheckedAt = past, past
				r.K.Sign(&r.B)
				testkeys.Write(t, r.K.Config.ClearancePath, r.B)
			case "stale-falsify":
				r.R.ExecutedAt = time.Now().UTC().Add(-24 * time.Hour).Format(time.RFC3339)
				r.SignReceipt(t)
			case "changed-challenge":
				r.Put(t, admission.ChallengePath, []byte("def other : Prop := True"))
			}
			code, err := cmdMidproofLookup(t.Context(), append(args, "--source", "loogle_mathlib4"), cfg)
			if code != 2 || err == nil || *calls != 0 || cfg.stdout.(*bytes.Buffer).Len() != 0 {
				t.Fatal("non-live admission allowed", kind, code, err)
			}
			for _, path := range []string{r.Path("04_proof/.midproof.lock"), r.Path("04_proof/citations_trace.json"), filepath.Join(filepath.Dir(r.K.Config.PolicyPath), "rate_state")} {
				if _, err := os.Stat(path); !os.IsNotExist(err) {
					t.Fatal("admission failure caused a write", err)
				}
			}
		})
	}
}
