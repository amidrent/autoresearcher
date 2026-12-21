package studio

import (
	"context"
	"crypto/tls"
	"encoding/base64"
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"net/http/httptest"
	"os"
	"slices"
	"strings"
	"testing"
	"testing/synctest"
	"time"

	studioui "autoresearcher/apps/studio"
	"autoresearcher/internal/admission"
	"autoresearcher/internal/proof"
)

type apiFixture struct {
	t              *testing.T
	s              *Server
	x              exampleRun
	owner, advisor Session
}

func testAPI(t *testing.T, readonly bool) *apiFixture {
	t.Helper()
	x := newExample(t)
	cfg := ServerConfig{DB: openTestDB(t, studioDBPath(t)), RunsDir: x.dir, ClearancePolicy: x.policy, ReadOnlyRuns: readonly, TrustProxyLoopback: true}
	if !readonly {
		cfg.Runner = NewLocalCLIAdapter(recordedRunner(t, x))
	}
	s, err := NewServer(cfg)
	mustOK(t, err)
	t.Cleanup(s.Close)
	a := &apiFixture{t: t, s: s, x: x}
	a.owner = testLogin(t, s.auth, createTestUser(t, s.auth, "owner", RoleOwner))
	a.advisor = testLogin(t, s.auth, createTestUser(t, s.auth, "advisor", RoleAdvisor))
	return a
}

func (a *apiFixture) call(session Session, route, body string, want int) *httptest.ResponseRecorder {
	a.t.Helper()
	method, path, _ := strings.Cut(route, " ")
	path = strings.ReplaceAll(path, "{run}", "/api/runs/"+a.x.id)
	r := authedRequest(method, path, session)
	r.Body = io.NopCloser(strings.NewReader(body))
	r.ContentLength = int64(len(body))
	r.Header.Set("Content-Type", "application/json")
	w := serveTest(a.s, r)
	if w.Code != want {
		a.t.Fatalf("%s %s: got %d, want %d", session.User.Role, route, w.Code, want)
	}
	return w
}

func decodeResponse[T any](t *testing.T, w *httptest.ResponseRecorder) T {
	t.Helper()
	var v T
	mustOK(t, json.Unmarshal(w.Body.Bytes(), &v))
	return v
}

func TestServerPublicAuthCSRFAndWebHeaders(t *testing.T) {
	a := testAPI(t, true)
	h := a.s.HTTPServer("127.0.0.1:0")
	equal(t, h.ReadHeaderTimeout, 5*time.Second)
	equal(t, h.IdleTimeout, time.Minute)
	equal(t, h.WriteTimeout, time.Duration(0))
	equal(t, h.TLSConfig.MinVersion, uint16(tls.VersionTLS12))
	w := a.call(Session{}, "GET /api/health", "", 200)
	equal(t, w.Header().Get("Content-Security-Policy"), webCSP)
	equal(t, w.Header().Get("Strict-Transport-Security"), "max-age=31536000; includeSubDomains")
	for _, peer := range []string{"192.0.2.1:9000", "127.0.0.1:9000"} {
		r := httptest.NewRequest("GET", "http://studio.test/api/health", nil)
		r.RemoteAddr = peer
		r.Header.Set("X-Forwarded-Proto", "https")
		equal(t, serveTest(a.s, r).Header().Get("Strict-Transport-Security") != "", strings.HasPrefix(peer, "127."))
	}
	for _, route := range []string{"GET /api/runs", "GET /api/events", "GET /api/admin/users", "GET /api/audit", "POST {run}/hints", "POST {run}/actions/start", "POST {run}/actions/publish", "GET /api/unknown"} {
		a.call(Session{}, route, "", 401)
	}
	login := serveTest(a.s, loginRequest("owner", testPassword))
	equal(t, login.Code, 200)
	s := decodeResponse[Session](t, login)
	cookies := login.Result().Cookies()
	equal(t, len(cookies), 1)
	s.Token = cookies[0].Value
	equal(t, cookies[0].Secure, true)
	equal(t, cookies[0].HttpOnly, true)
	a.call(s, "GET /api/auth/me", "", 200)
	bad := authedRequest("POST", "/api/auth/logout", s)
	bad.Header.Set("Origin", "https://unrelated.test")
	equal(t, serveTest(a.s, bad).Code, 403)
	a.call(s, "POST /api/auth/logout", "", 204)
	a.call(s, "GET /api/auth/me", "", 401)
	if !studioui.HasBundle() {
		a.call(Session{}, "GET /missing", "", 404)
	}
}

func TestServerOwnerOnlyAndHardRedStopMatrix(t *testing.T) {
	a := testAPI(t, false)
	denied := []string{"POST /api/proposals/1/promote", "POST {run}/actions/start", "POST {run}/actions/stop", "POST {run}/actions/restart", "PUT {run}/budget", "GET /api/admin/users", "POST /api/admin/users", "PATCH /api/admin/users/1", "GET /api/audit"}
	for _, route := range denied {
		w := a.call(a.advisor, route, "{}", 403)
		equal(t, decodeResponse[map[string]string](t, w)["error"], "rbac_denied")
	}
	for _, user := range []Session{a.owner, a.advisor} {
		w := a.call(user, "POST {run}/actions/publish", `{"token":"never reflect"}`, 403)
		equal(t, decodeResponse[map[string]string](t, w)["error"], "hard_red_stop")
	}
	entries := auditItems(t, a.s.db)
	counts := map[AuditEvent]int{}
	for _, e := range entries {
		counts[e.Event]++
	}
	equal(t, counts[AuditRBACDenied], len(denied))
	equal(t, counts[AuditHardRedStop], 2)
	w := a.call(a.owner, "GET /api/audit?after_id=0&limit=100", "", 200)
	equal(t, len(decodeResponse[[]AuditEntry](t, w)), len(entries))
	for _, bad := range []string{testPassword, "never reflect", a.owner.Token, a.advisor.CSRFToken} {
		equal(t, strings.Contains(w.Body.String(), bad), false)
	}
}

func TestServerSharedMatrixAndWorklog(t *testing.T) {
	a := testAPI(t, false)
	a.x.paper(t)
	for _, session := range []Session{a.owner, a.advisor} {
		for _, route := range []string{"/api/auth/me", "/api/me/preferences", "/api/runs", "{run}", "{run}/lean", "{run}/documents/Challenge.lean", "{run}/worklog", "{run}/hints", "{run}/annotations", "{run}/verdicts", "/api/proposals"} {
			w := a.call(session, "GET "+route, "", 200)
			noLeak(t, w.Body.Bytes())
		}
		w := a.call(session, "GET {run}/pdf", "", 200)
		equal(t, sha(w.Body.Bytes()), a.x.digest(t, pdfFile))
		a.collaborate(session)
	}
	a.call(a.owner, "PUT {run}/budget", `{"max_waves":1,"max_wall_minutes":5}`, 200)
	w := a.call(a.advisor, "GET {run}/worklog", "", 200)
	noLeak(t, w.Body.Bytes())
	log := decodeResponse[[]WorkEvent](t, w)
	kinds := map[string]bool{}
	for _, e := range log {
		kinds[e.Kind] = true
	}
	for _, kind := range []string{"milestone", "problem", "progress", "comparison", "receipt", "claim", "hint", "owner_action"} {
		if !kinds[kind] {
			t.Fatal("missing", kind)
		}
	}
	w = a.call(a.advisor, "GET {run}/lean", "", 200)
	equal(t, len(decodeResponse[LeanIndex](t, w).Claims), 3)
	w = a.call(a.advisor, "GET /api/runs", "", 200)
	list := decodeResponse[struct {
		Runs         []RunSummary
		Capabilities Capabilities
	}](t, w)
	equal(t, list.Capabilities.Mode, "local")
	equal(t, list.Capabilities.HintWrites, true)
	equal(t, list.Runs[0].EffectiveBudget, Budget{1, 5})
	equal(t, list.Runs[0].WavesDisplay, 1)
}

func TestLeanSourceMatchesDocumentAndDigest(t *testing.T) {
	a := testAPI(t, true)
	const file = "Solution/Core/Main.lean"
	const source = exampleSolution + `/-ok-/
def token : Nat := 1
lemma g (signature : Fin n -> Int) : signature = signature := rfl
`
	a.x.write(t, mainSolution, source)
	for _, verified := range []bool{false, true} {
		if verified {
			a.x.proofWithSource(t, source)
		}
		equal(t, scanned(t, a.s.scanner, a.x.id).HistoricalComplete, verified)
		for _, session := range []Session{a.owner, a.advisor} {
			idx := decodeResponse[LeanIndex](t, a.call(session, "GET {run}/lean", "", 200))
			equal(t, idx.Sources[file], source)
			equal(t, idx.FileDigests[file], sha([]byte(idx.Sources[file])))
			doc := a.call(session, "GET {run}/documents/"+file, "", 200)
			equal(t, doc.Body.String(), source)
			equal(t, doc.Header().Get("X-Artifact-SHA256"), idx.FileDigests[file])
		}
	}
}

func assertProjectionKeys(t *testing.T, raw json.RawMessage, fields string) {
	t.Helper()
	var object map[string]json.RawMessage
	mustOK(t, json.Unmarshal(raw, &object))
	equal(t, strings.Join(slices.Sorted(maps.Keys(object)), " "), fields)
}

func TestProofProjectionWireAndAdvisorPrivacy(t *testing.T) {
	a := testAPI(t, true)
	a.x.proof(t)
	before := a.s.revisions(t.Context())
	w := warningFixture(t, "b01:n", 1)
	w.Detail = `private-diagnostic /tmp/private-proof var/private/proof C:\private-proof controller_tab_id=hidden-control-tab`
	a.x.write(t, proofDir+warningLog, warningLines(t, w))
	a.x.graph(t, proof.ProofNode{LeanNode: proof.LeanNode{ID: w.NodeID}, NodeRevision: w.NodeRevision,
		LeanDeclID: exampleTarget, LiveSourcePath: "/tmp/private-proof"})
	a.x.critic(t, "1_l01_r0.json", proof.CriticReviewRecord{WaveEpoch: 1, BranchID: "b01", Verdict: "REVISE_SKETCH"})
	a.x.provenance(t, attributionFixture(t, "tier_32b", 125, 3))
	equal(t, slices.Equal(before, a.s.revisions(t.Context())), false)
	// Unknown metadata and unsafe directory entry names must not be reflected
	// through the older shared run projection or a file error, either.
	problem := a.x.signed.P
	problem.Statement = "Review /tmp/private-proof\ncontroller_tab_id=hidden-control-tab\nsignature: private-sig"
	a.x.json(t, admission.ProblemPath, problem)
	a.x.write(t, metaFile, `{"status":"proved","signature":"private-sig","controller_tab_id":"hidden-control-tab",
		"sources":{"untrusted":"signature: private-sig"},
		"raw_payload":"private-payload","candidate_point":{"x":"hidden-coordinate"},"secret":"private-field",
		"diagnostics":["/tmp/private-proof","var/private/private-proof","C:\\private-proof","controller_tab_id=hidden-control-tab","signature: private-sig"]}`)
	a.x.write(t, proofDir+criticDir+"/private-filename.json", `{"signature":"private-sig"}`)
	for _, session := range []Session{a.owner, a.advisor} {
		for _, route := range []string{"/api/runs", "{run}", "{run}/worklog", "{run}/lean", "{run}/hints", "{run}/annotations", "{run}/verdicts"} {
			res := a.call(session, "GET "+route, "", 200)
			noLeak(t, res.Body.Bytes())
			for _, forbidden := range []string{"private-", "hidden-", "internal-model", "privatecall", "controller_tab_id", "candidate_point",
				"verified_leaf_bindings", "raw_payload", "cumulative_cu_milli", "/tmp/", "var/private/", a.x.dir,
				base64.StdEncoding.EncodeToString([]byte("private-review-signature")), base64.StdEncoding.EncodeToString([]byte("private-proof-signature"))} {
				if strings.Contains(res.Body.String(), forbidden) {
					t.Fatalf("%s %s: leaked %q", session.User.Role, route, forbidden)
				}
			}
		}
	}
	wire := decodeResponse[struct {
		Warnings []json.RawMessage `json:"falsify_warnings"`
		Reviews  []json.RawMessage `json:"critic_reviews"`
		Summary  json.RawMessage   `json:"open_prover_summary"`
		Notices  []string          `json:"optional_projection_warnings"`
	}](t, a.call(a.advisor, "GET {run}", "", 200))
	equal(t, len(wire.Warnings), 1)
	equal(t, len(wire.Reviews), 1)
	equal(t, len(wire.Notices), 1)
	assertProjectionKeys(t, wire.Warnings[0], "branch_id defect_class detail lean_statement_sha256 mapped_decl node_id node_revision normalized_margin warning_id")
	assertProjectionKeys(t, wire.Reviews[0], "branch_id critic_family finding_count revision summary verdict wave_epoch")
	assertProjectionKeys(t, wire.Summary, "colab_calls colab_verified_leaves models total_colab_cu")
	var summary struct{ Models []json.RawMessage }
	mustOK(t, json.Unmarshal(wire.Summary, &summary))
	equal(t, len(summary.Models), 1)
	assertProjectionKeys(t, summary.Models[0], "calls cumulative_cu effective_dtype gpu model_id model_revision_sha verified_leaves")
	events := decodeResponse[[]WorkEvent](t, a.call(a.advisor, "GET {run}/worklog", "", 200))
	byKind := map[string]WorkEvent{}
	for _, e := range events {
		byKind[e.Kind] = e
	}
	equal(t, byKind["soft_warning"].Stage, 4)
	equal(t, byKind["soft_warning"].Declaration, exampleTarget)
	equal(t, byKind["soft_warning"].Summary, "SOFT_WARNING · direction_inverted · normalized margin 0.125")
	equal(t, byKind["critic_review"].Summary, "Pre-Lean Critic · b01 r0 · REVISE_SKETCH")
	equal(t, byKind["critic_review"].Wave, 1)
	a.call(a.advisor, "GET /api/audit", "", 403)
}

func (a *apiFixture) collaborate(s Session) {
	a.t.Helper()
	prefs := `{"preset":"warm-paper","surface_tone":1,"accent":"sage","contrast":"crisp"}`
	a.call(s, "PUT /api/me/preferences", prefs, 200)
	got := a.call(s, "GET /api/me/preferences", "", 200)
	equal(a.t, decodeResponse[AppearancePreferences](a.t, got).Preset, "light")
	a.call(s, "POST {run}/hints", `{"idempotency_key":"unique","body":"Prove ∀ n by induction."}`, 201)
	annotation := fmt.Sprintf(`{"anchor":"Challenge.lean:3","revision_sha256":%q,"body":"Inspect inductive step."}`, a.x.digest(a.t, admission.ChallengePath))
	a.call(s, "POST {run}/annotations", annotation, 201)
	a.call(s, "POST {run}/verdicts", `{"stage":6,"decision":"needs_revision","body":"Clarify the bound"}`, 201)
	a.call(s, "POST /api/proposals", `{"title":"Generalization","body":"Check larger classes"}`, 201)
}

func TestServerBoundAndUnboundDocuments(t *testing.T) {
	a := testAPI(t, true)
	a.x.paper(t)
	files := map[string]string{"paper.pdf": pdfFile, "paper.tex": texFile, "FORMALIST_AUDIT.md": formalReport, "REFEREE_AUDIT.md": refereeReport, "Challenge.lean": admission.ChallengePath, "Solution/Core/Main.lean": mainSolution}
	for name, path := range files {
		route := "GET {run}/documents/" + name
		before, err := os.ReadFile(a.x.path(path))
		mustOK(t, err)
		w := a.call(a.advisor, route, "", 200)
		equal(t, w.Header().Get("X-Artifact-SHA256"), sha(before))
		if path != pdfFile {
			noLeak(t, w.Body.Bytes())
			equal(t, strings.Contains(w.Body.String(), "private-locator"), false)
		}
		a.x.write(t, path, string(before)+", session `redacted-only-change`")
		a.call(a.owner, route, "", 409)
		if path == pdfFile {
			a.call(a.advisor, "GET {run}/pdf", "", 409)
		}
		if strings.HasSuffix(name, ".lean") {
			a.call(a.advisor, "GET {run}/lean", "", 409)
		}
		a.x.write(t, path, string(before))
	}
	for _, path := range []string{barrierFile, defenseFile} {
		a.x.write(t, path, "New proof note, session `private-locator`\n/home/hidden/ar\nSSH Herdr bb")
		_, name, _ := strings.Cut(path, "/")
		w := a.call(a.owner, "GET {run}/documents/"+name, "", 200)
		equal(t, w.Header().Get("X-Artifact-SHA256"), a.x.digest(t, path))
		noLeak(t, w.Body.Bytes())
		equal(t, strings.Contains(w.Body.String(), "private-locator"), false)
	}
	a.call(a.owner, "GET {run}/documents/problem.json", "", 404)
	a.call(a.owner, "GET /api/runs/%2e%2e", "", 400)
	a.call(a.owner, "GET /api/runs/missing", "", 404)
}

func TestVerdictSupersededByClaimMapAndDefense(t *testing.T) {
	a := testAPI(t, true)
	a.x.paper(t)
	for _, stage := range []int{6, 7} {
		a.call(a.advisor, "POST {run}/verdicts", fmt.Sprintf(`{"stage":%d,"decision":"approve"}`, stage), 201)
	}
	get := func() []Verdict { return decodeResponse[[]Verdict](t, a.call(a.owner, "GET {run}/verdicts", "", 200)) }
	v := get()
	equal(t, len(v), 2)
	equal(t, v[1].Superseded, false)
	original, err := os.ReadFile(a.x.path(claimsFile))
	mustOK(t, err)
	a.x.write(t, claimsFile, string(original)+"\n")
	v = get()
	equal(t, v[0].Superseded, true)
	equal(t, v[1].Superseded, true)
	a.call(a.owner, "POST {run}/verdicts", `{"stage":7,"decision":"approve"}`, 409)
	a.x.bindReviews(t)
	a.call(a.owner, "POST {run}/verdicts", `{"stage":7,"decision":"approve"}`, 201)
	equal(t, get()[2].Superseded, false)
	a.x.write(t, defenseFile, strings.Repeat("replacement ", 24))
	equal(t, get()[2].Superseded, true)
	w := a.call(a.advisor, "GET {run}/verdicts", "", 200)
	equal(t, strings.Contains(w.Body.String(), "attested"), false)
}

func TestOwnerRunControlsAndAdmin(t *testing.T) {
	a := testAPI(t, false)
	s := a.owner
	a.call(s, "POST {run}/actions/start", `{"stage":"admit"}`, 202)
	a.call(s, "PUT {run}/budget", `{"max_waves":2,"max_wall_minutes":12}`, 200)
	a.call(s, "POST {run}/actions/start", `{"stage":"proof-run"}`, 202)
	a.call(s, "POST {run}/actions/stop", "", 200)
	a.call(s, "POST {run}/actions/restart", "{}", 202)
	a.call(s, "POST {run}/actions/stop", "", 200)
	a.x.proof(t)
	result := decodeResponse[actionResult](t, a.call(s, "POST {run}/actions/restart", "", 201))
	equal(t, result, actionResult{a.x.id + "-r1", true})
	a.call(s, "POST {run}/actions/start", `{"stage":"proof-run"}`, 409)
	a.call(s, "POST {run}/actions/start", `{"stage":"publish"}`, 400)
	a.call(s, "POST /api/proposals", `{"title":"One","body":"Test"}`, 201)
	a.call(s, "POST /api/proposals/1/promote", "{}", 200)
	list := decodeResponse[[]Proposal](t, a.call(a.advisor, "GET /api/proposals", "", 200))
	equal(t, list[0].Promoted, true)
	input := fmt.Sprintf(`{"login":"new-user","role":"advisor","password":%q}`, testPassword)
	a.call(s, "POST /api/admin/users", input, 201)
	a.call(s, "PATCH /api/admin/users/3", `{"disabled":true}`, 200)
	a.call(s, "PATCH /api/admin/users/1", `{"role":"advisor"}`, 409)
	users := decodeResponse[[]User](t, a.call(s, "GET /api/admin/users", "", 200))
	equal(t, users[2].Disabled, true)
	checkServerAudit(t, a.s)
}

func checkServerAudit(t *testing.T, s *Server) {
	t.Helper()
	events := map[AuditEvent]bool{}
	for _, e := range auditItems(t, s.db) {
		events[e.Event] = true
	}
	for _, event := range []AuditEvent{AuditBudgetUpdated, AuditStageStarted, AuditStageStopped, AuditStageRestarted, AuditChildRunScaffolded, AuditProposalPromoted, AuditUserCreated, AuditUserDisabled} {
		if !events[event] {
			t.Fatal("missing audit", event)
		}
	}
}

func TestReadonlyAndVerbatimCollaboration(t *testing.T) {
	a := testAPI(t, true)
	w := a.call(a.owner, "POST {run}/hints", `{"idempotency_key":"x","body":"abc"}`, 409)
	equal(t, decodeResponse[map[string]string](t, w)["error"], "runs_readonly")
	a.call(a.owner, "POST {run}/actions/restart", "", 409)
	a.call(a.owner, "GET /api/runs", "", 200)
	if _, err := os.Stat(a.x.path("hints.jsonl")); !os.IsNotExist(err) {
		t.Fatal("unexpected run write")
	}
	s := writableServer(t, a.x, a.s.db)
	a.s = s
	body := "x < y ; bb = ssh ; ∀ n : ℕ, n = n"
	a.call(a.advisor, "POST {run}/hints", fmt.Sprintf(`{"idempotency_key":"key","body":%q}`, body), 201)
	hints := decodeResponse[[]struct{ Body string }](t, a.call(a.owner, "GET {run}/hints", "", 200))
	equal(t, hints[0].Body, body)
	input := fmt.Sprintf(`{"anchor":"Challenge.lean","revision_sha256":%q,"body":%q}`, a.x.digest(t, admission.ChallengePath), body)
	a.call(a.advisor, "POST {run}/annotations", input, 201)
	annotations := decodeResponse[[]Annotation](t, a.call(a.owner, "GET {run}/annotations", "", 200))
	equal(t, annotations[0].Body, body)
}

func TestWatchInvalidatesLiveArtifactChanges(t *testing.T) {
	x := newExample(t)
	scanner := scannerAt(t, x.dir, "")
	synctest.Test(t, func(t *testing.T) {
		s := &Server{controls: controls{scanner: scanner, runner: ReadOnlyAdapter{}}, hints: &hintStore{scanner: scanner}, broker: NewBroker(), watchDone: make(chan struct{})}
		ctx, cancel := context.WithCancel(t.Context())
		defer cancel()
		go s.watch(ctx)
		tick := func() { time.Sleep(5 * time.Second); synctest.Wait() }
		tick()
		client := s.broker.subscribe(User{ID: 1, Role: RoleAdvisor}, "")
		tick()
		equal(t, len(client.queue), 1)
		equal(t, (<-client.queue).Type, "runs")
		tick()
		equal(t, len(client.queue), 0)
		x.write(t, barrierFile, "No feasible certificate")
		tick()
		equal(t, len(client.queue), 1)
		cancel()
		<-s.watchDone
	})
}

func TestServerInvalidRequests(t *testing.T) {
	a := testAPI(t, false)
	for _, body := range []string{`{"body":"hint"}`, `{"body":"hint","idempotency_key":""}`, `{"idempotency_key":"k","idempotency_key":"k2"}`, `{} {}`, `null`, `{"unknown":"field"}`} {
		a.call(a.advisor, "POST {run}/hints", body, 400)
	}
	a.call(a.owner, "POST /api/proposals", strings.Repeat("x", 1<<20+1), 413)
	for _, body := range []string{`{"max_waves":0,"max_wall_minutes":1}`, `{"max_waves":9,"max_wall_minutes":1}`, `{"max_waves":1,"max_wall_minutes":241}`} {
		a.call(a.owner, "PUT {run}/budget", body, 422)
	}
	a.call(a.owner, "GET /api/audit?limit=0", "", 400)
	a.call(a.owner, "GET /api/audit?after_id=x", "", 400)
	a.call(a.owner, "PATCH /api/admin/users/bad", `{}`, 400)
	a.call(a.owner, "POST /api/proposals/0/promote", "", 400)
	a.call(a.owner, "POST {run}/annotations", `{"anchor":"test","body":"x","revision_sha256":"stale"}`, 409)
	a.call(a.owner, "POST {run}/verdicts", `{"stage":4,"decision":"approve"}`, 400)
	a.call(a.owner, "POST {run}/verdicts", `{"stage":6,"decision":"approve"}`, 409)
	a.call(a.owner, "POST {run}/actions/start", `{"stage":"proof-run","worker_cmd":"bad"}`, 400)
	a.call(a.owner, "POST {run}/actions/start", `{}`, 400)
}
