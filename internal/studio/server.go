package studio

import (
	"bytes"
	"context"
	"crypto/tls"
	"database/sql"
	"encoding/json"
	"encoding/json/jsontext"
	"errors"
	"io"
	"io/fs"
	"net/http"
	"path"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	studioui "autoresearcher/apps/studio"
	"autoresearcher/internal/pipeline"
)

const webCSP = "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data: blob:; font-src 'self'; connect-src 'self'; frame-src 'self' blob:; object-src 'self' blob:; base-uri 'none'; form-action 'self'; frame-ancestors 'self'"
const maxJSON = 1 << 20

type ServerConfig struct {
	DB                                    *DB
	RunsDir, ClearancePolicy              string
	Runner                                RunnerAdapter
	ReadOnlyRuns, AllowHintWrites         bool
	TrustProxyLoopback, InsecureDevCookie bool
}

type Server struct {
	controls
	auth      *Auth
	hints     *hintStore
	broker    *Broker
	handler   http.Handler
	cancel    context.CancelFunc
	watchDone chan struct{}
	close     sync.Once
}

func NewServer(c ServerConfig) (*Server, error) {
	if c.DB == nil {
		return nil, ErrInvalidRecord
	}
	if c.Runner == nil {
		c.Runner = ReadOnlyAdapter{}
	}
	scanner, err := NewScanner(c.RunsDir, c.ClearancePolicy)
	if err != nil {
		return nil, err
	}
	readonly := c.ReadOnlyRuns || (c.Runner.Capabilities().Mode == "readonly" && !c.AllowHintWrites)
	s := &Server{controls: controls{scanner, c.DB, c.Runner, readonly}, broker: NewBroker(), watchDone: make(chan struct{})}
	s.auth = NewAuth(c.DB, AuthOptions{Notifier: s.broker, TrustProxyLoopback: c.TrustProxyLoopback, InsecureDevCookie: c.InsecureDevCookie})
	s.hints = &hintStore{scanner: scanner, db: c.DB, readonly: readonly}
	if err := s.hints.reconcile(context.Background()); err != nil {
		scanner.Close()
		return nil, err
	}
	s.handler = s.routes()
	ctx, cancel := context.WithCancel(context.Background())
	s.cancel = cancel
	go s.watch(ctx)
	return s, nil
}

func (s *Server) Close() {
	s.close.Do(func() {
		s.broker.Close()
		s.cancel()
		<-s.watchDone
		s.runner.Close()
		s.scanner.Close()
	})
}

func (s *Server) HTTPServer(addr string) *http.Server {
	h := &http.Server{Addr: addr, Handler: s, ReadHeaderTimeout: 5 * time.Second, IdleTimeout: 60 * time.Second,
		TLSConfig: &tls.Config{MinVersion: tls.VersionTLS12}}
	h.RegisterOnShutdown(s.broker.Close)
	return h
}

func (s *Server) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	h := w.Header()
	h.Set("Content-Security-Policy", webCSP)
	h.Set("X-Content-Type-Options", "nosniff")
	h.Set("Referrer-Policy", "no-referrer")
	if r.TLS != nil || s.auth.trustedHTTPS(r) {
		h.Set("Strict-Transport-Security", "max-age=31536000; includeSubDomains")
	}
	if strings.HasPrefix(r.URL.Path, "/api/") {
		h.Set("Cache-Control", "no-store")
		if path.Clean(r.URL.Path) != r.URL.Path {
			authError(w, 400, "invalid_path")
			return
		}
		r.Body = http.MaxBytesReader(w, r.Body, maxJSON)
	}
	s.handler.ServeHTTP(w, r)
}

func studioAssets() http.Handler {
	assets := studioui.Assets()
	files := http.FileServerFS(assets)
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		path := strings.TrimPrefix(r.URL.Path, "/")
		if path != "" {
			st, err := fs.Stat(assets, path)
			if err != nil || st.IsDir() {
				r.URL.Path = "/"
			}
		}
		files.ServeHTTP(w, r)
	})
}

type endpoint func(*http.Request) (any, error)

type route struct {
	pattern string
	handle  endpoint
	status  int
	topic   string
}

func (s *Server) shared() []route {
	return []route{
		{"GET /api/me/preferences", s.preferences, 200, ""}, {"PUT /api/me/preferences", s.preferences, 200, ""},
		{"GET /api/runs", s.runs, 200, ""}, {"GET /api/runs/{id}", s.run, 200, ""},
		{"GET /api/runs/{id}/lean", s.lean, 200, ""}, {"GET /api/runs/{id}/worklog", s.history, 200, ""},
		{"GET /api/runs/{id}/hints", s.hint, 200, ""}, {"POST /api/runs/{id}/hints", s.hint, 201, "hints"},
		{"GET /api/runs/{id}/annotations", s.annotations, 200, ""}, {"POST /api/runs/{id}/annotations", s.annotations, 201, "annotations"},
		{"GET /api/runs/{id}/verdicts", s.verdicts, 200, ""}, {"POST /api/runs/{id}/verdicts", s.verdicts, 201, "verdicts"},
		{"GET /api/proposals", s.proposals, 200, ""}, {"POST /api/proposals", s.proposals, 201, "proposals"},
	}
}

func (s *Server) owners() []route {
	return []route{
		{"POST /api/proposals/{id}/promote", s.promote, 200, "proposals"},
		{"POST /api/runs/{id}/actions/start", s.action, 202, "runs"},
		{"POST /api/runs/{id}/actions/stop", s.action, 200, "runs"},
		{"POST /api/runs/{id}/actions/restart", s.action, 202, "runs"},
		{"PUT /api/runs/{id}/budget", s.budget, 200, "runs"},
		{"GET /api/admin/users", s.users, 200, ""}, {"POST /api/admin/users", s.users, 201, "admin"},
		{"PATCH /api/admin/users/{id}", s.patchUser, 200, "admin"}, {"GET /api/audit", s.audit, 200, ""},
	}
}

func (s *Server) routes() http.Handler {
	api := http.NewServeMux()
	api.HandleFunc("POST /api/auth/logout", s.auth.LogoutHandler)
	api.HandleFunc("GET /api/auth/me", s.auth.MeHandler)
	api.HandleFunc("GET /api/events", func(w http.ResponseWriter, r *http.Request) { s.broker.serve(w, r, s.auth) })
	api.HandleFunc("GET /api/runs/{id}/documents/{name...}", s.document)
	api.HandleFunc("GET /api/runs/{id}/pdf", s.document)
	api.HandleFunc("POST /api/runs/{id}/actions/publish", s.auth.HardRedStop)
	for _, rt := range s.shared() {
		api.Handle(rt.pattern, s.respond(rt))
	}
	for _, rt := range s.owners() {
		api.Handle(rt.pattern, s.auth.requireOwner(s.respond(rt)))
	}
	mux := http.NewServeMux()
	mux.HandleFunc("GET /api/health", func(w http.ResponseWriter, _ *http.Request) { writeJSON(w, 200, map[string]bool{"ok": true}) })
	mux.HandleFunc("POST /api/auth/login", s.auth.LoginHandler)
	mux.Handle("/api/", s.auth.RequireAuth(api))
	mux.Handle("/", studioAssets())
	return mux
}

func writeJSON(w http.ResponseWriter, code int, v any) {
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(code)
	_ = json.NewEncoder(w).Encode(v)
}

func writeAPIError(w http.ResponseWriter, err error) {
	var large *http.MaxBytesError
	switch {
	case errors.As(err, &large):
		authError(w, 413, "body_too_large")
	case errors.Is(err, errReadOnly):
		authError(w, 409, "runs_readonly")
	case errors.Is(err, errRunner):
		authError(w, 409, "runner_unavailable")
	case errors.Is(err, errHintConflict):
		authError(w, 409, "idempotency_conflict")
	case errors.Is(err, errStaleRevision):
		authError(w, 409, "stale_revision")
	case errors.Is(err, errArtifact), errors.Is(err, errConflict), errors.Is(err, errRotation):
		authError(w, 409, "integrity_conflict")
	case errors.Is(err, ErrInvalidBudget):
		authError(w, 422, "invalid_budget")
	case errors.Is(err, fs.ErrNotExist), errors.Is(err, sql.ErrNoRows):
		authError(w, 404, "not_found")
	default:
		WriteAuthError(w, err)
	}
}

func (s *Server) respond(rt route) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.ContentLength > maxJSON {
			authError(w, 413, "body_too_large")
			return
		}
		v, err := rt.handle(r)
		if err != nil {
			writeAPIError(w, err)
			return
		}
		code := rt.status
		if result, ok := v.(actionResult); ok && result.RequiresAdmission {
			code = 201
		}
		if rt.topic != "" {
			id := ""
			if strings.HasPrefix(r.URL.Path, "/api/runs/") {
				id = r.PathValue("id")
			}
			s.broker.publish(rt.topic, id)
		}
		if r.Method != http.MethodGet {
			s.broker.publish("audit", "")
		}
		writeJSON(w, code, v)
	})
}

func decodeRequest(r *http.Request, v any, optional bool) error {
	data, err := io.ReadAll(r.Body)
	if err != nil {
		return err
	}
	if optional && len(data) == 0 {
		return nil
	}
	if !jsontext.Value(data).IsValid() || !bytes.HasPrefix(bytes.TrimSpace(data), []byte("{")) {
		return ErrInvalidRecord
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(v); err != nil {
		return ErrInvalidRecord
	}
	return nil
}

func actor(r *http.Request) User { session, _ := RequestSession(r); return session.User }

func numericID(r *http.Request) (int64, error) {
	id, err := strconv.ParseInt(r.PathValue("id"), 10, 64)
	if err != nil || id < 1 {
		return 0, ErrInvalidRecord
	}
	return id, nil
}

func (s *Server) preferences(r *http.Request) (any, error) {
	uid := actor(r).ID
	if r.Method == http.MethodGet {
		return s.db.Preferences(r.Context(), uid)
	}
	var p AppearancePreferences
	if err := decodeRequest(r, &p, false); err != nil {
		return nil, err
	}
	return p, s.db.SetPreferences(r.Context(), uid, p)
}

func (s *Server) capabilities() Capabilities {
	c := s.runner.Capabilities()
	if s.readonly {
		return ReadOnlyAdapter{}.Capabilities()
	}
	c.HintWrites = true
	return c
}

func (s *Server) runs(r *http.Request) (any, error) {
	ids, err := s.scanner.IDs()
	if err != nil {
		return nil, err
	}
	list := []RunSummary{}
	for _, id := range ids {
		run, err := s.scan(r.Context(), id)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return nil, err
		}
		list = append(list, run.RunSummary)
	}
	return map[string]any{"runs": projection(list), "capabilities": s.capabilities()}, nil
}

func (s *Server) run(r *http.Request) (any, error) {
	run, err := s.scan(r.Context(), r.PathValue("id"))
	if err != nil {
		return nil, err
	}
	return projection(run), nil
}

func (s *Server) lean(r *http.Request) (any, error) {
	run, err := s.scanner.Scan(r.PathValue("id"))
	if err != nil {
		return nil, err
	}
	if run.leanConflict() {
		return nil, errConflict
	}
	// Only this typed source map bypasses metadata redaction. An arbitrary
	// "sources" key in a diagnostic must not grant the same exemption.
	idx := run.lean
	idx.Sources = nil
	view, ok := projection(idx).(map[string]any)
	if !ok {
		return nil, errConflict
	}
	sources := make(map[string]string, len(run.lean.Sources))
	for file, source := range run.lean.Sources {
		if publicKey(file) {
			sources[file] = run.leanSource(source)
		}
	}
	view["sources"] = sources
	return view, nil
}

func (s *Server) document(w http.ResponseWriter, r *http.Request) {
	run, err := s.scanner.Scan(r.PathValue("id"))
	if err != nil {
		writeAPIError(w, err)
		return
	}
	name := r.PathValue("name")
	if name == "" && strings.HasSuffix(r.URL.Path, "/pdf") {
		name = "paper.pdf"
	}
	data, digest, err := run.document(name)
	if err != nil {
		writeAPIError(w, err)
		return
	}
	w.Header().Set("X-Artifact-SHA256", digest)
	w.Header().Set("Content-Type", "text/plain; charset=utf-8")
	if name == "paper.pdf" {
		w.Header().Set("Content-Type", "application/pdf")
	}
	w.WriteHeader(200)
	_, _ = w.Write(data)
}

func (s *Server) history(r *http.Request) (any, error) {
	id := r.PathValue("id")
	run, err := s.scanner.Scan(id)
	if err != nil {
		return nil, err
	}
	hints, err := s.hints.list(id)
	if err != nil {
		return nil, err
	}
	log, err := s.db.worklog(r.Context(), run, hints)
	return projection(log), err
}

func (s *Server) hint(r *http.Request) (any, error) {
	id := r.PathValue("id")
	if r.Method == http.MethodGet {
		return s.hints.list(id)
	}
	// A missing digest is optional. An explicit empty string or null must not
	// silently downgrade a revision-bound request to an unbound hint.
	var input struct {
		HintInput
		Context *struct {
			pipeline.HintContext
			Revision json.RawMessage `json:"revision_sha256"`
		} `json:"context"`
	}
	if err := decodeRequest(r, &input, false); err != nil {
		return nil, err
	}
	if c := input.Context; c != nil {
		if c.Revision != nil && (json.Unmarshal(c.Revision, &c.RevisionSHA256) != nil || c.RevisionSHA256 == "") {
			return nil, ErrInvalidRecord
		}
		input.HintInput.Context = &c.HintContext
	}
	return s.hints.queue(r.Context(), id, actor(r), input.HintInput)
}

func (s *Server) annotations(r *http.Request) (any, error) {
	var input struct {
		Anchor   string `json:"anchor"`
		Revision string `json:"revision_sha256"`
		Body     string `json:"body"`
	}
	if r.Method == http.MethodPost {
		if err := decodeRequest(r, &input, false); err != nil {
			return nil, err
		}
	}
	// Take the validation snapshot after receiving the entire request body.
	run, err := s.scanner.Scan(r.PathValue("id"))
	if err != nil {
		return nil, err
	}
	if r.Method == http.MethodGet {
		return s.db.Annotations(r.Context(), run.ID)
	}
	if !run.matchesRevision(input.Anchor, input.Revision) {
		return nil, errStaleRevision
	}
	a := Annotation{RunID: run.ID, Anchor: input.Anchor, RevisionSHA256: input.Revision, Body: input.Body}
	id, err := s.db.AddAnnotation(r.Context(), actor(r).ID, a)
	return map[string]int64{"id": id}, err
}

func (s *Server) verdicts(r *http.Request) (any, error) {
	run, err := s.scanner.Scan(r.PathValue("id"))
	if err != nil {
		return nil, err
	}
	if r.Method == http.MethodGet {
		return s.db.Verdicts(r.Context(), run.ID, run.Fingerprints)
	}
	var input struct {
		Stage       int    `json:"stage"`
		Decision    string `json:"decision"`
		Body        string `json:"body"`
		Fingerprint string `json:"fingerprint"`
	}
	if err := decodeRequest(r, &input, false); err != nil {
		return nil, err
	}
	if input.Stage != 6 && input.Stage != 7 {
		return nil, ErrInvalidRecord
	}
	fp := run.Fingerprints[input.Stage]
	if fp == "" || run.Stages[input.Stage-1] != "complete" || input.Fingerprint != "" && fp != input.Fingerprint {
		return nil, errConflict
	}
	v := Verdict{RunID: run.ID, Stage: input.Stage, Decision: input.Decision, Body: input.Body, Fingerprint: fp}
	id, err := s.db.RecordVerdict(r.Context(), actor(r).ID, v)
	return map[string]any{"id": id, "fingerprint": fp}, err
}

func (s *Server) proposals(r *http.Request) (any, error) {
	if r.Method == http.MethodGet {
		return s.db.Proposals(r.Context())
	}
	var input struct {
		Title string `json:"title"`
		Body  string `json:"body"`
	}
	if err := decodeRequest(r, &input, false); err != nil {
		return nil, err
	}
	id, err := s.db.AddProposal(r.Context(), actor(r).ID, Proposal{Title: input.Title, Body: input.Body})
	return map[string]int64{"id": id}, err
}

func (s *Server) promote(r *http.Request) (any, error) {
	id, err := numericID(r)
	if err != nil {
		return nil, err
	}
	if err := decodeRequest(r, &struct{}{}, true); err != nil {
		return nil, err
	}
	return map[string]int64{"id": id}, s.db.PromoteProposal(r.Context(), actor(r).ID, id)
}

func (s *Server) action(r *http.Request) (any, error) {
	var input struct {
		Stage string `json:"stage"`
	}
	if err := decodeRequest(r, &input, true); err != nil {
		return nil, err
	}
	if input.Stage != "" && !allowedStage(input.Stage) {
		return nil, ErrInvalidRecord
	}
	// An owner could have been revoked while streaming a request body.
	session, _ := RequestSession(r)
	if !s.auth.activeSession(r.Context(), session) {
		return nil, ErrUnauthenticated
	}
	_, action, _ := strings.Cut(r.Pattern, "/actions/")
	return s.act(r.Context(), runAction{id: r.PathValue("id"), action: action, stage: input.Stage, actor: session.User.ID})
}

func (s *Server) budget(r *http.Request) (any, error) {
	var b Budget
	if err := decodeRequest(r, &b, false); err != nil {
		return nil, err
	}
	run, err := s.scanner.Scan(r.PathValue("id"))
	if err != nil {
		return nil, err
	}
	return b, s.db.SetBudget(r.Context(), actor(r).ID, BudgetOverride{run.ID, b}, run.BudgetCap)
}

func (s *Server) users(r *http.Request) (any, error) {
	if r.Method == http.MethodGet {
		return s.db.Users(r.Context())
	}
	var user NewUser
	if err := decodeRequest(r, &user, false); err != nil {
		return nil, err
	}
	return s.auth.CreateUser(r.Context(), actor(r).ID, user)
}

func (s *Server) patchUser(r *http.Request) (any, error) {
	id, err := numericID(r)
	if err != nil {
		return nil, err
	}
	var patch UserPatch
	if err := decodeRequest(r, &patch, false); err != nil {
		return nil, err
	}
	return s.auth.UpdateUser(r.Context(), actor(r).ID, id, patch)
}

func (s *Server) audit(r *http.Request) (any, error) {
	q := r.URL.Query()
	after, limit := int64(0), 100
	var err error
	if q.Has("after_id") {
		after, err = strconv.ParseInt(q.Get("after_id"), 10, 64)
	}
	if err != nil {
		return nil, ErrInvalidRecord
	}
	if q.Has("limit") {
		limit, err = strconv.Atoi(q.Get("limit"))
	}
	if err != nil {
		return nil, ErrInvalidRecord
	}
	return s.db.AuditLog(r.Context(), after, limit)
}

// External workers write receipts and ACKs without contacting Studio. Poll
// only while someone is subscribed; broadcast invalidations, never raw data.
func (s *Server) revisions(ctx context.Context) []string {
	ids, _ := s.scanner.IDs()
	versions := []string{}
	for _, id := range ids {
		if ctx.Err() != nil {
			break
		}
		r, err := s.scanner.Scan(id)
		if err != nil {
			continue
		}
		hints, _ := s.hints.list(id)
		// Advisory changes refresh both detail and history, not evidence fingerprints.
		data, _ := json.Marshal([]any{id, r.Files, r.Stages, r.Eligible, s.runner.Running(id), hints, r.proofProjection})
		versions = append(versions, sha(data))
	}
	return versions
}

func (s *Server) watch(ctx context.Context) {
	defer close(s.watchDone)
	ticker := time.NewTicker(5 * time.Second)
	defer ticker.Stop()
	var last []string
	for {
		select {
		case <-ctx.Done():
			return
		case <-ticker.C:
			if !s.broker.active() {
				last = nil
				continue
			}
			next := s.revisions(ctx)
			if !slices.Equal(last, next) {
				s.broker.publish("runs", "")
			}
			last = next
		}
	}
}
