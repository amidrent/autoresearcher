package proof

import (
	"bytes"
	"context"
	"errors"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty/testdata/testkeys"
)

type lookupTransport func(*http.Request) (*http.Response, error)

func (f lookupTransport) RoundTrip(r *http.Request) (*http.Response, error) { return f(r) }

func lookupResponse() *http.Response {
	return &http.Response{StatusCode: 200, Header: http.Header{"Content-Type": {"application/json"}}, Body: io.NopCloser(strings.NewReader(
		`{"meta":{"count":900},"results":[{"id":"W1","doi":"https://doi.org/10.1234/example","title":"Proof","abstract":"fixture-lookup"}]}`))}
}

func lookupQuery() MidproofQuery {
	return MidproofQuery{Source: "openalex_works", Query: "public mathematics", TopK: 3, BranchID: "b01"}
}

func lookupRun(t *testing.T) (*runfixture.Run, Retriever, *atomic.Int32) {
	t.Helper()
	r := runfixture.New(t)
	trust := filepath.Dir(r.K.Config.PolicyPath)
	must(t, os.Chmod(trust, 0700))
	r.K.P.AllowPrivate = true
	testkeys.Write(t, r.K.Config.PolicyPath, r.K.P)
	r.P.Track, r.P.DomainProfile = "track1", "bsu-control"
	r.Rebind(t)
	admitLookup(t, r)
	must(t, os.Mkdir(r.Path(proofDir), 0700))
	turn, err := BeginStrategistTurn(r.Dir)
	must(t, err)
	t.Cleanup(func() { _ = turn.Close() })
	creds := filepath.Join(trust, "credentials.env")
	writeTest(t, creds, []byte("OPENALEX_API_KEY=fixture-lookup\nGITHUB_READONLY_TOKEN=fixture-repository\n"))
	calls := new(atomic.Int32)
	client := Retriever{RunDir: r.Dir, PolicyPath: r.K.Config.PolicyPath, MaxQueries: 4, StrategistTokenFile: turn.TokenFile(), CredentialsEnv: creds,
		Transport: lookupTransport(func(*http.Request) (*http.Response, error) {
			calls.Add(1)
			return lookupResponse(), nil
		})}
	return r, client, calls
}

func admitLookup(t *testing.T, r *runfixture.Run) {
	t.Helper()
	card, err := admission.Admit(r.Dir, r.K.Config.PolicyPath)
	if err != nil || !card.Admitted() || card.HardFail {
		t.Fatal("expected a live, signed, admitted fixture", err, card.Verdict)
	}
}

func traceFor(t *testing.T, r *runfixture.Run) CitationsTrace {
	t.Helper()
	var c CitationsTrace
	must(t, Decode(readTest(t, r.Path(proofDir+"/"+traceName)), &c))
	return c
}

func TestMidproofTurnLeaseAndRotation(t *testing.T) {
	t.Parallel()
	root := t.TempDir()
	must(t, os.Mkdir(filepath.Join(root, proofDir), 0700))
	first, err := BeginStrategistTurn(root)
	must(t, err)
	if _, err := BeginStrategistTurn(root); err == nil {
		t.Fatal("overwrote live turn")
	}
	path := first.TokenFile()
	old, err := presentedToken(path)
	must(t, err)
	must(t, old.check(first.stage))
	must(t, first.Close())
	if _, err := os.Lstat(path); !os.IsNotExist(err) {
		t.Fatal("token retained on turn exit")
	}
	second, err := BeginStrategistTurn(root)
	must(t, err)
	defer second.Close()
	if old.check(second.stage) == nil {
		t.Fatal("previous turn retained authority")
	}
	current, err := presentedToken(path)
	must(t, err)
	must(t, second.file.Close()) // controller killed; path still present
	if current.check(second.stage) == nil {
		t.Fatal("orphan token still authorizes lookup")
	}
}

func TestMidproofAuthenticationBeforeDispatch(t *testing.T) {
	t.Parallel()
	for _, kind := range []string{"missing", "mismatch", "omitted", "presented-symlink", "presented-mode", "active-symlink", "active-mode", "hardlink", "orphan", "terminal", "guard", "seal", "journal"} {
		t.Run(kind, func(t *testing.T) {
			r, client, calls := lookupRun(t)
			active := client.StrategistTokenFile
			copy := filepath.Join(t.TempDir(), "presented")
			writeTest(t, copy, readTest(t, active))
			client.StrategistTokenFile = copy
			switch kind {
			case "missing":
				must(t, os.Remove(active))
			case "mismatch":
				writeTest(t, copy, []byte(strings.Repeat("x", 26)))
			case "omitted":
				client.StrategistTokenFile = ""
			case "presented-symlink":
				client.StrategistTokenFile += "-link"
				must(t, os.Symlink(copy, client.StrategistTokenFile))
			case "presented-mode":
				must(t, os.Chmod(copy, 0644))
			case "active-symlink":
				must(t, os.Remove(active))
				must(t, os.Symlink(copy, active))
			case "active-mode":
				must(t, os.Chmod(active, 0640))
			case "hardlink":
				must(t, os.Link(active, active+"-hard"))
			case "orphan":
				must(t, os.Remove(active))
				writeTest(t, active, readTest(t, copy))
			case "terminal":
				r.Put(t, "04_proof/run_meta.json", []byte(`{"status":"proved"}`))
			case "guard":
				r.Put(t, "04_proof/guard_state.json", []byte(`{"waves_completed":2,"consecutive_stall_waves":1,"best_sorry_count":1,"status":"interrupted"}`))
			case "seal":
				r.Put(t, "04_proof/proof_provenance.json", []byte(`{}`))
			case "journal":
				r.Put(t, "04_proof/.commit_journal.json", []byte(`{}`))
			}
			if _, err := client.Lookup(t.Context(), lookupQuery()); !errors.Is(err, ErrStrategist) || calls.Load() != 0 {
				t.Fatal("unauthorized lookup", err)
			}
			if _, err := os.Stat(r.Path("04_proof/.midproof.lock")); !os.IsNotExist(err) {
				t.Fatal("unauthorized lookup changed run state")
			}
		})
	}
}

func TestMidproofPrivateAcrossAllSources(t *testing.T) {
	t.Parallel()
	r, client, calls := lookupRun(t)
	if !r.K.P.AllowPrivate || r.P.PublicBenchmark {
		t.Fatal("not testing production red-team permission")
	}
	// The helper even appears in signed public search terms. That does
	// not release a custom declaration on a non-benchmark run.
	challenge := `noncomputable section
namespace SecretProject.Sub
private def hiddenHelper : Nat := 1
lemma«quotedHelper» : True := trivial
end SecretProject.Sub
end
` + runfixture.Challenge
	r.Put(t, admission.ChallengePath, []byte(challenge))
	r.P.ChallengeSHA256 = digest([]byte(challenge))
	r.P.TargetDecl = "Solution.secret_conic_bound"
	r.P.PublicSearchTerms = []string{"public mathematics", "hiddenHelper", "hidden helper", "quotedHelper", "SecretProject", "secret_conic_bound"}
	r.Rebind(t)
	m, err := r.P.ToCandidateManifest()
	must(t, err)
	r.B.Manifest, r.B.Sweep.ManifestSHA256, r.B.Vote.ManifestSHA256 = m, m.Digest(), m.Digest()
	r.K.Sign(&r.B)
	testkeys.Write(t, r.K.Config.ClearancePath, r.B)
	admitLookup(t, r)
	q := lookupQuery()
	for _, src := range []string{"loogle_mathlib4", "arxiv_api", "openalex_works", "github_code", "formal_conjectures"} {
		q.Source = src
		for _, q.Query = range []string{"hiddenHelper", "HIDDEN helper", "quotedHelper", "SecretProject", "secret_conic_bound", "Example.square", "square", "successor", "example-square", "public mathematics privateDraft"} {
			if _, err := client.Lookup(t.Context(), q); !errors.Is(err, ErrPrivateQuery) {
				t.Fatalf("%s did not block private term %q: %v", src, q.Query, err)
			}
		}
	}
	if calls.Load() != 0 {
		t.Fatal("private data was disclosed")
	}
	if _, err := os.Stat(r.Path("04_proof/citations_trace.json")); !os.IsNotExist(err) {
		t.Fatal("rejected local query spent quota")
	}
}

func TestMidproofLeanDeclarationPrivacy(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		source  string
		private []string
	}{
		{"noncomputable section\nnamespace Foo\ntheorem secret_foo : True := trivial", []string{"Foo", "secret_foo", "secret foo"}},
		{"section\ndef secretHelper := 1", []string{"secretHelper"}},
		{"noncomputable section\n/-- doc -/\ntheorem secretGoal : True := trivial", []string{"secretGoal"}},
		{"section\nlemma hiddenLemma : True := trivial", []string{"hiddenLemma"}},
		{"section\nlemma«secret» : True := trivial", []string{"secret"}},
		{"noncomputable section\nopen Finset\nsection Foo", []string{"Foo"}},
		{"namespace A.B", []string{"A", "B", "A.B"}},
		{"theorem A.b : True := trivial", []string{"A", "b", "A.b"}},
		{"theorem Ab.Cd.Inner.«my_secret» : True := trivial", []string{"AbCd", "Inner", "my secret"}},
		{"theorem «my_secret» : True := trivial", []string{"my_secret"}},
		{"instance (priority := high) secretInst : Inhabited Nat := ⟨0⟩", []string{"secretInst"}},
		{"", []string{"target_leaf", "target leaf", "Project", "challenge_leaf", "Subspace"}},
	} {
		p := admission.Problem{TargetDecl: "Solution.Project.target_leaf", ChallengeDecl: "Challenge.Subspace.challenge_leaf",
			PublicSearchTerms: append(tc.private, "open set", "section namespace def", "solution challenge")}
		for _, q := range tc.private {
			if publicQuery(p, []byte(tc.source), q) {
				t.Errorf("private query %q allowed for %q", q, tc.source)
			}
		}
		for _, q := range []string{"cauchy schwarz theorem", "lemma", "open set", "section namespace def", "solution challenge"} {
			if !publicQuery(p, []byte(tc.source), q) {
				t.Errorf("public query %q rejected for %q", q, tc.source)
			}
		}
	}
}

func TestMidproofPublicVocabulary(t *testing.T) {
	t.Parallel()
	p := admission.Problem{ProblemID: "erdos-123", PublicSearchTerms: []string{"graph theory", "auxiliary", "secret name", "cauchy schwarz", "add_comm", "Δbound", "hiddenByComment"}}
	challenge := []byte(`/- private def graph : Nat := 0 -/
namespace Auxiliary
@[simp] private noncomputable def Local.add_comm := 1
lemma «secret name» : True := trivial
lemma/- a /- nested -/ comment -/hiddenByComment : True := trivial
opaque Δbound : Nat
structure CauchySchwarz where
end Auxiliary`)
	for _, q := range []string{"auxiliary", "add_comm", "secret name", "hiddenByComment", "Δbound", "Cauchy Schwarz", "secret%20name", "auxiliary\u200b", "unknown", "erdos-123"} {
		if publicQuery(p, challenge, q) {
			t.Fatal("unexpected public query", q)
		}
	}
	for _, q := range []string{"graph theory", "Nat → Nat", "(?a → ?b) → List ?a → List ?b", "Finset.sum", "convex optimization"} {
		if !publicQuery(p, challenge, q) {
			t.Fatal("public math rejected", q)
		}
	}
	p.PublicBenchmark = true
	for _, q := range []string{"Erdos 123 graph", "erdos-123", "Cauchy Schwarz", "auxiliary", "Nat.add_comm"} {
		if !publicQuery(p, challenge, q) {
			t.Fatal("public benchmark term rejected", q)
		}
	}
	for _, q := range []string{"Erdos 123 privateDraft", "Local.add_comm", "Unknown.private", "graph\nprivate", "http://example.invalid"} {
		if publicQuery(p, challenge, q) {
			t.Fatal("benchmark enabled arbitrary disclosure", q)
		}
	}
}

func TestMidproofReservationAndSanitizedDelivery(t *testing.T) {
	t.Parallel()
	r, client, _ := lookupRun(t)
	q := lookupQuery()
	copy := filepath.Join(t.TempDir(), "presented")
	writeTest(t, copy, readTest(t, client.StrategistTokenFile))
	client.StrategistTokenFile = copy
	client.Transport = lookupTransport(func(*http.Request) (*http.Response, error) {
		trace := traceFor(t, r)
		if len(trace.Entries) != 1 || trace.Entries[0].Status != "reserved" || trace.Entries[0].QuerySHA256 != digest([]byte(q.Query)) || trace.MaxQueries != 4 {
			t.Fatal("reservation was not published before HTTP")
		}
		return lookupResponse(), nil
	})
	refs, err := client.Lookup(t.Context(), q)
	must(t, err)
	trace := traceFor(t, r)
	e := trace.Entries[0]
	raw := readTest(t, r.Path("04_proof/retrieved_refs/q-001.json"))
	if refs.QueryID != "q-001" || !bytes.Equal(raw, canonical(t, refs)) || e.Status != "delivered" || e.Disposition != "consulted" || e.ResultSHA256 != digest(raw) || !e.SecretRedactionChecked || !refs.SecretRedactionChecked {
		t.Fatal("unbound delivered reference")
	}
	if len(refs.Hits) != 1 || refs.Hits[0].Snippet != "[redacted]" || bytes.Contains(raw, []byte("fixture-lookup")) || bytes.Contains(canonical(t, trace), []byte(q.Query)) {
		t.Fatal("stored credential or raw query")
	}
	must(t, filepath.WalkDir(r.Path(proofDir), func(path string, ent os.DirEntry, err error) error {
		if strings.HasSuffix(path, ".lean") {
			t.Fatal("external Lean file imported")
		}
		return err
	}))
}

func TestMidproofFinalSlotRaceAndPermanentLock(t *testing.T) {
	t.Parallel()
	r, client, calls := lookupRun(t)
	client.MaxQueries = 2
	_, err := client.Lookup(t.Context(), lookupQuery())
	must(t, err)
	lock := r.Path("04_proof/.midproof.lock")
	before, err := os.Lstat(lock)
	must(t, err)
	client.MaxQueries = 12
	const contenders = 6
	errs := make(chan error, contenders)
	for range contenders {
		go func() {
			_, err := client.Lookup(t.Context(), lookupQuery())
			errs <- err
		}()
	}
	success := 0
	for range contenders {
		if err := <-errs; err == nil {
			success++
		} else if !errors.Is(err, ErrMidproofQuota) {
			t.Fatal(err)
		}
	}
	after, err := os.Lstat(lock)
	must(t, err)
	trace := traceFor(t, r)
	if success != 1 || calls.Load() != 2 || !os.SameFile(before, after) || trace.MaxQueries != 2 || len(trace.Entries) != 2 || trace.Entries[1].QueryID != "q-002" {
		t.Fatal("concurrent quota overspend or lock replacement")
	}
	if after.Size() != 2 {
		t.Fatal("missing quota high-water mark")
	}
	must(t, os.Remove(r.Path("04_proof/citations_trace.json")))
	if err := FinalizeWinningCitations(r.Dir, "b01", nil, []QueryDisposition{}); !errors.Is(err, ErrInvalid) {
		t.Fatal("sealed a deleted charged trace", err)
	}
	if _, err := client.Lookup(t.Context(), lookupQuery()); err == nil || calls.Load() != 2 {
		t.Fatal("missing trace reset permanent quota")
	}
}

func TestMidproofTightenedQuotaAndRollback(t *testing.T) {
	t.Parallel()
	r, client, calls := lookupRun(t)
	_, err := client.Lookup(t.Context(), lookupQuery())
	must(t, err)
	original := traceFor(t, r)
	client.MaxQueries = 1
	if _, err := client.Lookup(t.Context(), lookupQuery()); !errors.Is(err, ErrMidproofQuota) || traceFor(t, r).MaxQueries != 1 {
		t.Fatal("already-spent quota was not tightened")
	}
	client.MaxQueries = 12
	for _, bad := range []CitationsTrace{original, {SchemaVersion: CitationsTraceSchema, MaxQueries: 1}} {
		r.Put(t, "04_proof/citations_trace.json", canonical(t, bad))
		if _, err := client.Lookup(t.Context(), lookupQuery()); !errors.Is(err, ErrInvalid) || calls.Load() != 1 {
			t.Fatal("trace rollback restored a spent slot", err)
		}
	}
}

func TestMidproofCanceledLockWait(t *testing.T) {
	t.Parallel()
	r, _, _ := lookupRun(t)
	stage, err := openStage(r.Dir, false)
	must(t, err)
	defer stage.Close()
	log, err := openCitations(t.Context(), stage, 2)
	must(t, err)
	defer log.lock.Close()
	ctx, cancel := context.WithTimeout(t.Context(), 50*time.Millisecond)
	defer cancel()
	if _, err := openCitations(ctx, stage, 2); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatal("lock wait ignored the caller deadline", err)
	}
}

func TestMidproofRechecksTurnAfterPacing(t *testing.T) {
	t.Parallel()
	r, client, calls := lookupRun(t)
	path := filepath.Join(filepath.Dir(client.PolicyPath), "rate_state", "openalex_works.lock")
	writeTest(t, path, nil)
	f, err := os.OpenFile(path, os.O_RDWR, 0600)
	must(t, err)
	defer f.Close()
	must(t, syscall.Flock(int(f.Fd()), syscall.LOCK_EX))
	done := make(chan error, 1)
	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()
	go func() {
		_, err := client.Lookup(ctx, lookupQuery())
		done <- err
	}()
	for {
		if _, err := os.Stat(r.Path("04_proof/citations_trace.json")); err == nil {
			break
		}
		select {
		case err := <-done:
			t.Fatal("lookup finished before reservation", err)
		case <-ctx.Done():
			t.Fatal("timed out waiting for reservation")
		case <-time.After(5 * time.Millisecond):
		}
	}
	must(t, os.Remove(client.StrategistTokenFile))
	must(t, syscall.Flock(int(f.Fd()), syscall.LOCK_UN))
	if err := <-done; !errors.Is(err, ErrStrategist) || calls.Load() != 0 {
		t.Fatal("dispatched after turn revocation", err)
	}
	if traceFor(t, r).Entries[0].Status != "failed" {
		t.Fatal("revocation refunded a reserved slot")
	}
}

func TestMidproofFailedAndCrashedCallsStayCharged(t *testing.T) {
	t.Parallel()
	r, client, calls := lookupRun(t)
	client.Transport = lookupTransport(func(*http.Request) (*http.Response, error) {
		if calls.Add(1) == 2 {
			panic("crash after reservation")
		}
		return nil, errors.New("fixture-lookup")
	})
	if _, err := client.Lookup(t.Context(), lookupQuery()); err == nil || strings.Contains(err.Error(), "fixture-lookup") {
		t.Fatal("failed request succeeded or disclosed credentials")
	}
	client.MaxQueries = 2
	func() {
		defer func() {
			if recover() != "crash after reservation" {
				t.Fatal("missing simulated crash")
			}
		}()
		_, _ = client.Lookup(t.Context(), lookupQuery())
	}()
	client.MaxQueries = 12
	if _, err := client.Lookup(t.Context(), lookupQuery()); !errors.Is(err, ErrMidproofQuota) || calls.Load() != 2 {
		t.Fatal("charged slot was refunded", err)
	}
	trace := traceFor(t, r)
	if trace.MaxQueries != 2 || len(trace.Entries) != 2 || trace.Entries[0].Status != "failed" || trace.Entries[1].Status != "reserved" {
		t.Fatal("loss of durable charges")
	}
	must(t, FinalizeWinningCitations(r.Dir, "b01", nil, nil))
	must(t, FinalizeWinningCitations(r.Dir, "b01", nil, []QueryDisposition{}))
	for _, e := range traceFor(t, r).Entries {
		if e.Disposition != "abandoned" || e.UsedInWinningProof {
			t.Fatal("unconsumed failure was credited")
		}
	}
}

func TestMidproofUnsafeArtifacts(t *testing.T) {
	t.Parallel()
	for _, name := range []string{midproofLock, traceName, "retrieved_refs"} {
		r, client, calls := lookupRun(t)
		outside := t.TempDir()
		must(t, os.Symlink(outside, r.Path(proofDir+"/"+name)))
		_, err := client.Lookup(t.Context(), lookupQuery())
		if err == nil || name != "retrieved_refs" && calls.Load() != 0 {
			t.Fatal("followed alias", name)
		}
		files, err := os.ReadDir(outside)
		must(t, err)
		if len(files) != 0 {
			t.Fatal("wrote through alias")
		}
	}
}

func TestValidateQueryDispositions(t *testing.T) {
	t.Parallel()
	used := QueryDisposition{QueryID: "q-001", Disposition: "used_in_plan", CitationKey: "mp1"}
	drop := QueryDisposition{QueryID: "q-002", Disposition: "discarded", DiscardReason: "not applicable"}
	ids := []string{used.QueryID, drop.QueryID}
	must(t, ValidateQueryDispositions(ids, []QueryDisposition{drop, used}))
	must(t, ValidateQueryDispositions(nil, []QueryDisposition{}))
	for _, bad := range [][]QueryDisposition{
		nil, {}, {used}, {drop, drop}, {drop, used, used}, {used, {QueryID: "q-003", Disposition: "discarded", DiscardReason: "other"}},
		{used, {QueryID: drop.QueryID, Disposition: "discarded", DiscardReason: "  "}},
		{drop, {QueryID: used.QueryID, Disposition: "used_in_plan"}},
		{drop, {QueryID: used.QueryID, Disposition: "used_in_plan", CitationKey: "key", DiscardReason: "conflict"}},
		{drop, {QueryID: used.QueryID, Disposition: "used_in_winning_proof", CitationKey: "key"}},
	} {
		if ValidateQueryDispositions(ids, bad) == nil {
			t.Fatal("accepted incomplete or invalid classification", bad)
		}
	}
	if ValidateQueryDispositions(nil, nil) == nil || ValidateQueryDispositions([]string{"q-001", "q-001"}, []QueryDisposition{used, drop}) == nil {
		t.Fatal("missing disposition array or duplicate delivery accepted")
	}
}

func TestFinalizeWinningCitationsWithoutReservation(t *testing.T) {
	t.Parallel()
	root := t.TempDir()
	stage := filepath.Join(root, proofDir)
	must(t, os.Mkdir(stage, 0700))
	must(t, FinalizeWinningCitations(root, "b01", nil, nil))
	// Same state as an aborted first lookup after lock creation, before reserve.
	if mark := readTest(t, filepath.Join(stage, midproofLock)); len(mark) != 0 {
		t.Fatal("finalization charged a slot")
	}
	must(t, FinalizeWinningCitations(root, "b01", nil, []QueryDisposition{}))
	if err := FinalizeWinningCitations(root, "b01", nil, []QueryDisposition{{QueryID: "q-001", Disposition: "discarded", DiscardReason: "unused"}}); !errors.Is(err, ErrInvalid) {
		t.Fatal("accepted a disposition without a trace", err)
	}
	if _, err := os.Lstat(filepath.Join(stage, traceName)); !os.IsNotExist(err) {
		t.Fatal("unexpected trace without reservations", err)
	}
}

func TestFinalizeWinningCitations(t *testing.T) {
	t.Parallel()
	r, client, _ := lookupRun(t)
	var dispositions []QueryDisposition
	q := lookupQuery()
	for i, branch := range []string{"b01", "b02", "b03", "b01"} {
		q.BranchID = branch
		refs, err := client.Lookup(t.Context(), q)
		must(t, err)
		d := QueryDisposition{QueryID: refs.QueryID, Disposition: "used_in_plan"}
		switch i {
		case 0:
			d.CitationKey = refs.Hits[0].CitationKey
		case 3:
			d.Disposition, d.DiscardReason = "discarded", "no matching theorem"
		default:
			d.CanonicalID = refs.Hits[0].CanonicalID
		}
		dispositions = append(dispositions, d)
	}
	finalize := func(ds []QueryDisposition) error { return FinalizeWinningCitations(r.Dir, "b01", []string{"b02"}, ds) }
	before := canonical(t, traceFor(t, r))
	if finalize(dispositions[:3]) == nil {
		t.Fatal("omitted delivery")
	}
	dispositions[0].CanonicalID = "doi:10.1234/forgery"
	if finalize(dispositions) == nil {
		t.Fatal("substituted work")
	}
	dispositions[0].CanonicalID = ""
	last := r.Path("04_proof/retrieved_refs/q-004.json")
	original := readTest(t, last)
	writeTest(t, last, []byte(`{}`))
	if finalize(dispositions) == nil || !bytes.Equal(before, canonical(t, traceFor(t, r))) {
		t.Fatal("tampering succeeded or partially published")
	}
	writeTest(t, last, original)
	must(t, finalize(dispositions))
	trace := traceFor(t, r)
	for i, want := range []string{"used_in_winning_proof", "used_in_winning_proof", "abandoned", "consulted"} {
		e := trace.Entries[i]
		if e.Disposition != want || e.UsedInWinningProof != (i < 2) || i < 3 && (e.CanonicalID != "doi:10.1234/example" || e.CitationKey == "") {
			t.Fatal("wrong attribution", i, e)
		}
	}
	if finalize(dispositions) == nil {
		t.Fatal("accepted repeated attribution")
	}
}
