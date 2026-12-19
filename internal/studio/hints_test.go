package studio

import (
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"sync"
	"syscall"
	"testing"

	"autoresearcher/internal/pipeline"
)

func writableServer(t *testing.T, x exampleRun, db *DB) *Server {
	t.Helper()
	s, err := NewServer(ServerConfig{DB: db, RunsDir: x.dir, AllowHintWrites: true})
	mustOK(t, err)
	t.Cleanup(s.Close)
	return s
}

func TestHintAuditRecoveryAcrossRestart(t *testing.T) {
	x := newExample(t)
	path := studioDBPath(t)
	db, err := OpenDB(path)
	mustOK(t, err)
	first := writableServer(t, x, db)
	user := createTestUser(t, first.auth, "advisor", RoleAdvisor)
	_, err = db.sql.Exec(`CREATE TRIGGER inject_hint_failure BEFORE INSERT ON audit_log WHEN NEW.event='hint_queued'
	 BEGIN SELECT RAISE(ABORT,'injected failure'); END;`)
	mustOK(t, err)
	input := HintInput{Key: "unique-math-key", Body: "∑ f(x)\nsecond line"}
	_, err = first.hints.queue(t.Context(), x.id, user, input)
	if err == nil {
		t.Fatal("audit failure not propagated")
	}
	wantEvents(t, db, AuditUserCreated)
	events, err := first.hints.list(x.id)
	mustOK(t, err)
	equal(t, len(events), 1)
	_, err = db.sql.Exec(`DROP TRIGGER inject_hint_failure`)
	mustOK(t, err)
	first.Close()
	mustOK(t, db.Close())
	reopened := openTestDB(t, path)
	second := writableServer(t, x, reopened)
	wantEvents(t, reopened, AuditUserCreated, AuditHintReconciled)
	got, err := second.hints.queue(t.Context(), x.id, user, input)
	mustOK(t, err)
	equal(t, got, events[0])
	equal(t, got.HintID, "h_"+sha([]byte(x.id + ":advisor:unique-math-key"))[:24])
	events, err = second.hints.list(x.id)
	mustOK(t, err)
	equal(t, len(events), 1)
	equal(t, events[0].Body, input.Body)
	wantEvents(t, reopened, AuditUserCreated, AuditHintReconciled)
	st, err := os.Stat(x.path("hints.jsonl"))
	mustOK(t, err)
	equal(t, st.Mode(), os.FileMode(0600))
}

func TestConcurrentHintRetries(t *testing.T) {
	x := newExample(t)
	s := writableServer(t, x, openTestDB(t, studioDBPath(t)))
	user := createTestUser(t, s.auth, "math", RoleOwner)
	var wg sync.WaitGroup
	for i := range 20 {
		wg.Go(func() {
			key := fmt.Sprintf("key-%d", i%5)
			_, err := s.hints.queue(t.Context(), x.id, user, HintInput{Key: key, Body: "A\nB"})
			if err != nil {
				t.Error(err)
			}
		})
	}
	wg.Wait()
	items, err := s.hints.list(x.id)
	mustOK(t, err)
	equal(t, len(items), 5)
	equal(t, len(auditItems(t, s.db)), 6)
	root, err := s.scanner.open(x.id)
	mustOK(t, err)
	defer root.Close()
	mustOK(t, pipeline.AppendHint(root, pipeline.HintEvent{HintID: items[0].HintID, Status: "delivered"}))
	mustOK(t, s.hints.reconcile(t.Context()))
	equal(t, len(auditItems(t, s.db)), 6)
}

func TestHintKeyRequiredAndRunReadOnly(t *testing.T) {
	x := newExample(t)
	a := testAuth(t)
	for _, key := range []string{"", " ", "ключ", strings.Repeat("x", 129), "x\ny"} {
		_, err := hintFor(x.id, "u", HintInput{Key: key, Body: "proof"})
		wantErr(t, err, ErrInvalidRecord)
	}
	_, err := hintFor(x.id, "u", HintInput{Key: strings.Repeat("x", 128), Body: "proof"})
	mustOK(t, err)
	s, err := NewServer(ServerConfig{DB: a.db, RunsDir: x.dir, ReadOnlyRuns: true, AllowHintWrites: true})
	mustOK(t, err)
	defer s.Close()
	_, err = s.hints.queue(t.Context(), x.id, User{}, HintInput{Key: "K", Body: "B"})
	wantErr(t, err, errReadOnly)
	if _, err := os.Stat(x.path("hints.jsonl")); !os.IsNotExist(err) {
		t.Fatal("readonly modified run")
	}
}

func (a *apiFixture) submitHint(input HintInput, conflict string) pipeline.HintEvent {
	a.t.Helper()
	data, err := json.Marshal(input)
	mustOK(a.t, err)
	if conflict != "" {
		w := a.call(a.advisor, "POST {run}/hints", string(data), 409)
		equal(a.t, decodeResponse[map[string]string](a.t, w)["error"], conflict)
		return pipeline.HintEvent{}
	}
	w := a.call(a.advisor, "POST {run}/hints", string(data), 201)
	return decodeResponse[pipeline.HintEvent](a.t, w)
}

func TestAnchoredHintHTTPRoundTripAndRetryAfterACK(t *testing.T) {
	a := testAPI(t, false)
	a.x.proof(t)
	ctx := pipeline.HintContext{Stage: 4, Anchor: "Solution/Core/Main.lean#L3-L4", DeclarationID: exampleTarget, RevisionSHA256: a.x.digest(t, mainSolution)}
	input := HintInput{Key: "proof", Body: "Try ∀ n.\nUse induction.", Context: &ctx}
	queued := a.submitHint(input, "")
	equal(t, queued.Status, "queued")
	equal(t, *queued.Context, ctx)
	equal(t, queued.Body, input.Body)
	equal(t, a.submitHint(input, "").Timestamp, queued.Timestamp)
	changed := ctx
	changed.Anchor = "Solution/Core/Main.lean#L4"
	for _, retry := range []HintInput{
		{Key: input.Key, Body: "another suggestion", Context: &ctx},
		{Key: input.Key, Body: input.Body, Context: &changed},
		{Key: input.Key, Body: input.Body},
	} {
		a.submitHint(retry, "idempotency_conflict")
	}
	legacy := a.submitHint(HintInput{Key: "old", Body: "No context"}, "")
	equal(t, legacy.Context, nil)
	root, err := a.s.scanner.open(a.x.id)
	mustOK(t, err)
	defer root.Close()
	for _, state := range []string{"delivered", "acknowledged"} {
		mustOK(t, pipeline.AppendHint(root, pipeline.HintEvent{HintID: queued.HintID, Status: state}))
	}
	a.x.write(t, mainSolution, "theorem changed : True := by trivial")
	equal(t, a.submitHint(input, "").Timestamp, queued.Timestamp)
	input.Key = "new"
	a.submitHint(input, "stale_revision")
	onDisk, err := pipeline.ReadHints(root)
	mustOK(t, err)
	listed := decodeResponse[[]pipeline.HintEvent](t, a.call(a.owner, "GET {run}/hints", "", 200))
	for _, events := range [][]pipeline.HintEvent{onDisk, listed} {
		equal(t, len(events), 4)
		equal(t, *events[0].Context, ctx)
		equal(t, events[0].HintID, queued.HintID)
		equal(t, events[1].Context, nil)
		equal(t, events[2].Context, nil)
		equal(t, events[3].Status, "acknowledged")
	}
}

func TestHintContextValidationHTTP(t *testing.T) {
	a := testAPI(t, false)
	for _, ctx := range []pipeline.HintContext{
		{Stage: -1}, {Stage: 8}, {DeclarationID: strings.Repeat("λ", 257)}, {Anchor: strings.Repeat("a", 257)},
		{Anchor: "a\x00b"}, {DeclarationID: "a\nb"}, {Anchor: "a\u0085b"}, {DeclarationID: "a\x7fb"},
		{Anchor: "Solution/../Other.lean"}, {DeclarationID: "a..b"}, {Anchor: "/absolute"},
		{RevisionSHA256: strings.Repeat("f", 63)}, {RevisionSHA256: strings.Repeat("A", 64)}, {RevisionSHA256: strings.Repeat("z", 64)},
	} {
		data, err := json.Marshal(HintInput{Key: "invalid", Body: "idea", Context: &ctx})
		mustOK(t, err)
		a.call(a.advisor, "POST {run}/hints", string(data), 400)
	}
	for _, value := range []string{`""`, `null`, `123`, `[]`} {
		data := fmt.Sprintf(`{"idempotency_key":"invalid","body":"idea","context":{"revision_sha256":%s}}`, value)
		a.call(a.advisor, "POST {run}/hints", data, 400)
	}
	for _, key := range []string{"zero", "seven"} {
		ctx := pipeline.HintContext{Anchor: strings.Repeat("λ", 256)}
		if key == "seven" {
			ctx.Stage = 7
		}
		got := a.submitHint(HintInput{Key: key, Body: "idea", Context: &ctx}, "")
		equal(t, *got.Context, ctx)
	}
}

func TestHintRevisionRequiresItsOwnArtifact(t *testing.T) {
	a := testAPI(t, false)
	a.x.paper(t)
	digest := a.x.digest(t, mainSolution)
	for i, ctx := range []pipeline.HintContext{
		{Anchor: "Challenge.lean#L3", RevisionSHA256: digest},
		{Anchor: "unknown.lean", DeclarationID: exampleTarget, RevisionSHA256: digest},
		{Anchor: "Challenge.lean#L3", DeclarationID: exampleTarget, RevisionSHA256: digest},
		{DeclarationID: "Solution.Core.removed", RevisionSHA256: digest},
		{DeclarationID: "Challenge.lean:noisy_adr_characterization", RevisionSHA256: digest},
		{RevisionSHA256: digest},
	} {
		a.submitHint(HintInput{Key: fmt.Sprint(i), Body: "idea", Context: &ctx}, "stale_revision")
	}
	for i, ctx := range []pipeline.HintContext{
		{DeclarationID: exampleTarget, RevisionSHA256: digest},
		{DeclarationID: "Solution/Core/Main.lean:noisy_adr_characterization", RevisionSHA256: digest},
		{Anchor: mainSolution + "#L3", RevisionSHA256: digest},
		{Anchor: "DEFENSE_RU.md#sec", RevisionSHA256: a.x.digest(t, defenseFile)},
	} {
		got := a.submitHint(HintInput{Key: fmt.Sprint(i), Body: "idea", Context: &ctx}, "")
		equal(t, *got.Context, ctx)
	}
}

func TestHintRechecksRevisionBeforeAppend(t *testing.T) {
	x := newExample(t)
	x.write(t, mainSolution, "theorem result : True := by sorry")
	root, err := scannerAt(t, x.dir, "").open(x.id)
	mustOK(t, err)
	defer root.Close()
	ctx := &pipeline.HintContext{Anchor: mainSolution + "#L1", RevisionSHA256: x.digest(t, mainSolution)}
	file := scanEvidence(root, x.id).hintPath(ctx)
	equal(t, file, mainSolution)
	x.write(t, mainSolution, "theorem result : True := by trivial")
	_, err = appendOnce(root, pipeline.HintEvent{HintID: "H1", Status: "queued", Body: "idea", Context: ctx}, file)
	wantErr(t, err, errStaleRevision)
	events, err := pipeline.ReadHints(root)
	mustOK(t, err)
	equal(t, len(events), 0)
}

func TestHintLogRejectsAliases(t *testing.T) {
	x := newExample(t)
	s := writableServer(t, x, openTestDB(t, studioDBPath(t)))
	user := createTestUser(t, s.auth, "math", RoleOwner)
	file := x.path("hints.jsonl")
	target := x.path("other")
	x.write(t, "other", "")
	for _, makeBad := range []func() error{
		func() error { return os.Link(target, file) }, func() error { return os.Symlink(target, file) }, func() error { return syscall.Mkfifo(file, 0600) },
	} {
		mustOK(t, makeBad())
		_, err := s.hints.queue(t.Context(), x.id, user, HintInput{Key: "K", Body: "B"})
		if err == nil {
			t.Fatal("accepted alias or FIFO")
		}
		mustOK(t, os.Remove(file))
	}
	equal(t, x.digest(t, "other"), sha(nil))
}
