package studio

import (
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"net/http"
	"net/http/cookiejar"
	"net/http/httptest"
	"slices"
	"strings"
	"testing"
)

type revokeChannel chan int64

func (ch revokeChannel) RevokeUser(uid int64) { ch <- uid }

func checkRevoked(t *testing.T, a *Auth, ch revokeChannel, s Session) {
	t.Helper()
	select {
	case uid := <-ch:
		equal(t, uid, s.User.ID)
	default:
		t.Fatal("no synchronous revocation notification")
	}
	_, err := a.Session(t.Context(), s.Token)
	wantErr(t, err, ErrUnauthenticated)
}

func authedRequest(method, path string, s Session) *http.Request {
	r := httptest.NewRequest(method, "https://studio.test"+path, nil)
	r.AddCookie(&http.Cookie{Name: SessionCookieName, Value: s.Token})
	if method != "GET" {
		r.Header.Set("X-CSRF-Token", s.CSRFToken)
		r.Header.Set("Origin", "https://studio.test")
	}
	return r
}

func serveTest(h http.Handler, r *http.Request) *httptest.ResponseRecorder {
	w := httptest.NewRecorder()
	h.ServeHTTP(w, r)
	return w
}

func testProtected(w http.ResponseWriter, r *http.Request) {
	s, ok := RequestSession(r)
	if !ok || s.User.ID == 0 {
		w.WriteHeader(http.StatusInternalServerError)
		return
	}
	w.WriteHeader(http.StatusNoContent)
}

func TestSharedAndOwnerRBACMatrix(t *testing.T) {
	a := testAuth(t)
	owner := testLogin(t, a, createTestUser(t, a, "owner", RoleOwner))
	advisor := testLogin(t, a, createTestUser(t, a, "reader", RoleAdvisor))
	shared := a.RequireAuth(http.HandlerFunc(testProtected))
	admin := a.RequireOwner(http.HandlerFunc(testProtected))
	for _, route := range []string{"GET /api/events", "GET /api/runs/r1", "GET /api/runs/r1/pdf", "POST /api/runs/r1/annotations",
		"POST /api/runs/r1/hints", "POST /api/runs/r1/verdicts", "POST /api/proposals", "PUT /api/me/preferences"} {
		method, path, _ := strings.Cut(route, " ")
		equal(t, serveTest(shared, httptest.NewRequest(method, path, nil)).Code, 401)
		equal(t, serveTest(shared, authedRequest(method, path, owner)).Code, 204)
		equal(t, serveTest(shared, authedRequest(method, path, advisor)).Code, 204)
	}
	ownerOnly := []string{"POST /api/runs/r1/actions/start", "POST /api/runs/r1/actions/stop", "POST /api/runs/r1/actions/restart",
		"PUT /api/runs/r1/budget", "POST /api/proposals/1/promote", "GET /api/admin/users", "POST /api/admin/users",
		"PATCH /api/admin/users/1", "GET /api/audit"}
	for _, route := range ownerOnly {
		method, path, _ := strings.Cut(route, " ")
		equal(t, serveTest(admin, httptest.NewRequest(method, path, nil)).Code, 401)
		equal(t, serveTest(admin, authedRequest(method, path, owner)).Code, 204)
		denied := serveTest(admin, authedRequest(method, path, advisor))
		equal(t, denied.Code, 403)
		equal(t, denied.Body.String(), "{\"error\":\"rbac_denied\"}\n")
	}
	denials := auditItems(t, a.db)[4:]
	equal(t, len(denials), len(ownerOnly))
	for _, e := range denials {
		equal(t, e.Event, AuditRBACDenied)
		equal(t, e.ActorID, advisor.User.ID)
	}
}

func TestCSRFAndOriginRequiredTogether(t *testing.T) {
	a := testAuth(t)
	s := testLogin(t, a, createTestUser(t, a, "reader", RoleAdvisor))
	h := a.RequireAuth(http.HandlerFunc(testProtected))
	for _, origin := range []string{"https://studio.test", "tauri://localhost", "http://tauri.localhost", "https://tauri.localhost"} {
		r := authedRequest("POST", "/api/proposals", s)
		r.Header.Set("Origin", origin)
		equal(t, serveTest(h, r).Code, 204)
	}
	for _, origin := range []string{"", "null", "http://studio.test", "https://studio.test:80", "https://studio.test.evil.test",
		"https://studio.test" + "@evil.test", "https://evil.test" + "@studio.test", "https://studio.test/", "tauri://localhost.evil.test", "http://tauri.localhost:1234"} {
		r := authedRequest("PUT", "/api/me/preferences", s)
		r.Header.Set("Origin", origin)
		equal(t, serveTest(h, r).Code, 403)
	}
	for _, method := range []string{"HEAD", "POST", "PATCH", "PUT", "DELETE", "OPTIONS"} {
		r := authedRequest(method, "/api/proposals", s)
		r.Header.Del("Origin")
		equal(t, serveTest(h, r).Code, 403)
		r.Header.Set("Origin", "https://studio.test")
		r.Header.Del("X-CSRF-Token")
		equal(t, serveTest(h, r).Code, 403)
		r.Header.Set("X-CSRF-Token", randomToken())
		equal(t, serveTest(h, r).Code, 403)
	}
	for _, header := range []string{"X-CSRF-Token", "Origin"} {
		r := authedRequest("POST", "/api/proposals", s)
		r.Header.Add(header, r.Header.Get(header))
		equal(t, serveTest(h, r).Code, 403)
	}
	equal(t, serveTest(h, authedRequest("GET", "/api/events", s)).Code, 204)
}

func TestOriginSchemeBehindLoopbackProxy(t *testing.T) {
	a := testAuth(t)
	r := httptest.NewRequest("POST", "http://studio.test:8443/api/proposals", nil)
	r.RemoteAddr = "127.0.0.1:8443"
	r.Header.Set("Origin", "http://studio.test:8443")
	equal(t, a.validOrigin(r), true)
	r.Header.Set("X-Forwarded-Proto", "https")
	r.Header.Set("Origin", "https://studio.test:8443")
	equal(t, a.validOrigin(r), false)
	a.options.TrustProxyLoopback = true
	equal(t, a.validOrigin(r), true)
	r.RemoteAddr = "192.0.2.1:8443"
	equal(t, a.validOrigin(r), false)
}

func TestHardRedStopForBothRolesAndNoRequestSecrets(t *testing.T) {
	a := testAuth(t)
	mux := http.NewServeMux()
	mux.Handle("POST /api/runs/{id}/actions/publish", a.RequireAuth(http.HandlerFunc(a.HardRedStop)))
	for _, role := range []Role{RoleOwner, RoleAdvisor} {
		s := testLogin(t, a, createTestUser(t, a, string(role), role))
		r := authedRequest("POST", "/api/runs/run-1/actions/publish?credential="+s.Token, s)
		r.Header.Set("Authorization", "Bearer "+s.CSRFToken)
		w := serveTest(mux, r)
		equal(t, w.Code, 403)
		equal(t, w.Body.String(), "{\"error\":\"hard_red_stop\"}\n")
		items := auditItems(t, a.db)
		e := items[len(items)-1]
		equal(t, e.Event, AuditHardRedStop)
		equal(t, e.ActorID, s.User.ID)
		equal(t, e.RunID, "run-1")
		data, err := json.Marshal(items)
		mustOK(t, err)
		if bytes.Contains(data, []byte(s.Token)) || bytes.Contains(data, []byte(s.CSRFToken)) {
			t.Fatal("request secret logged")
		}
	}
	wantEvents(t, a.db, AuditUserCreated, AuditLoginOK, AuditHardRedStop, AuditUserCreated, AuditLoginOK, AuditHardRedStop)
}

func TestImmediateRevocationAfterPasswordDemotionAndDisable(t *testing.T) {
	a := testAuth(t)
	ch := make(revokeChannel, 8)
	a.options.Notifier = ch
	ctx := t.Context()
	first := createTestUser(t, a, "first", RoleOwner)
	target, err := a.CreateUser(ctx, first.ID, NewUser{Login: "second", Role: RoleOwner, Password: testPassword})
	mustOK(t, err)
	s := testLogin(t, a, target)
	other := testLogin(t, a, target)
	newPass := "updated fixture passphrase"
	_, err = a.UpdateUser(ctx, first.ID, target.ID, UserPatch{Password: &newPass})
	mustOK(t, err)
	checkRevoked(t, a, ch, s)
	_, err = a.Session(ctx, other.Token)
	wantErr(t, err, ErrUnauthenticated)
	_, err = a.Login(ctx, target.Login, testPassword, testIP)
	wantErr(t, err, ErrInvalidCredentials)
	s, err = a.Login(ctx, target.Login, newPass, testIP)
	mustOK(t, err)
	advisor := RoleAdvisor
	_, err = a.UpdateUser(ctx, first.ID, target.ID, UserPatch{Role: &advisor})
	mustOK(t, err)
	checkRevoked(t, a, ch, s)
	s, err = a.Login(ctx, target.Login, newPass, testIP)
	mustOK(t, err)
	equal(t, s.User.Role, RoleAdvisor)
	off := true
	_, err = a.UpdateUser(ctx, target.ID, first.ID, UserPatch{Disabled: &off})
	wantErr(t, err, ErrForbidden)
	_, err = a.UpdateUser(ctx, first.ID, first.ID, UserPatch{Disabled: &off})
	wantErr(t, err, ErrLastOwner)
	equal(t, len(ch), 0)
	_, err = a.UpdateUser(ctx, first.ID, target.ID, UserPatch{Disabled: &off})
	mustOK(t, err)
	checkRevoked(t, a, ch, s)
	_, err = a.db.AddProposal(ctx, target.ID, Proposal{Title: "title", Body: "body"})
	wantErr(t, err, ErrForbidden)
	wantEvents(t, a.db, AuditUserCreated, AuditUserCreated, AuditLoginOK, AuditLoginOK, AuditUserPasswordChanged,
		AuditLoginBadPassword, AuditLoginOK, AuditUserUpdated, AuditLoginOK, AuditUserDisabled)
}

func TestLogoutAndDisableRollbackDoNotNotify(t *testing.T) {
	a := testAuth(t)
	ch := make(revokeChannel, 2)
	a.options.Notifier = ch
	s := testLogin(t, a, createTestUser(t, a, "reader", RoleAdvisor))
	_, err := a.db.sql.Exec(`CREATE TRIGGER reject_audit BEFORE INSERT ON audit_log BEGIN SELECT RAISE(ABORT,'unavailable'); END`)
	mustOK(t, err)
	ctx := t.Context()
	if err := a.Logout(ctx, s.Token); err == nil {
		t.Fatal("logout without an audit row")
	}
	off := true
	if _, err := a.UpdateUser(ctx, 0, s.User.ID, UserPatch{Disabled: &off}); err == nil {
		t.Fatal("disable without an audit row")
	}
	equal(t, len(ch), 0)
	_, err = a.Session(ctx, s.Token)
	mustOK(t, err)
	wantEvents(t, a.db, AuditUserCreated, AuditLoginOK)
}

func TestSessionCookieDefaultsAndInsecureLocalException(t *testing.T) {
	a := testAuth(t)
	r := httptest.NewRequest("GET", "http://localhost/", nil)
	r.RemoteAddr = "127.0.0.1:8000"
	cookie := func() *http.Cookie {
		w := httptest.NewRecorder()
		a.setCookie(w, r, randomToken())
		return w.Result().Cookies()[0]
	}
	equal(t, cookie().Secure, true)
	a.options.InsecureDevCookie = true
	equal(t, cookie().Secure, false)
	r.RemoteAddr = "192.0.2.4:8000"
	equal(t, cookie().Secure, true)
	r.RemoteAddr = "127.0.0.1:8000"
	a.options.TrustProxyLoopback = true
	r.Header.Set("X-Forwarded-Proto", "https")
	equal(t, cookie().Secure, true)
}

func studioAuthServer(t *testing.T, a *Auth) *httptest.Server {
	t.Helper()
	mux := http.NewServeMux()
	mux.HandleFunc("POST /api/auth/login", a.LoginHandler)
	mux.Handle("GET /api/auth/me", a.RequireAuth(http.HandlerFunc(a.MeHandler)))
	mux.Handle("POST /api/auth/logout", a.RequireAuth(http.HandlerFunc(a.LogoutHandler)))
	srv := httptest.NewTLSServer(mux)
	t.Cleanup(srv.Close)
	jar, err := cookiejar.New(nil)
	mustOK(t, err)
	srv.Client().Jar = jar
	return srv
}

func readResponse(t *testing.T, r *http.Response, status int) []byte {
	t.Helper()
	defer r.Body.Close()
	equal(t, r.StatusCode, status)
	data, err := io.ReadAll(r.Body)
	mustOK(t, err)
	return data
}

func TestHTTPSLoginMeLogoutAndReplay(t *testing.T) {
	a := testAuth(t)
	ch := make(revokeChannel, 2)
	a.options.Notifier = ch
	u := createTestUser(t, a, "reader", RoleAdvisor)
	srv := studioAuthServer(t, a)
	client := srv.Client()
	resp, err := client.Post(srv.URL+"/api/auth/login", "application/json", loginRequest(u.Login, testPassword).Body)
	mustOK(t, err)
	data := readResponse(t, resp, 200)
	equal(t, resp.Header.Get("Cache-Control"), "no-store")
	equal(t, len(resp.Cookies()), 1)
	cookie := resp.Cookies()[0]
	equal(t, cookie.Name, SessionCookieName)
	equal(t, cookie.HttpOnly, true)
	equal(t, cookie.Secure, true)
	equal(t, cookie.SameSite, http.SameSiteLaxMode)
	equal(t, cookie.Path, "/")
	equal(t, cookie.MaxAge, 7*24*60*60)
	if bytes.Contains(data, []byte(cookie.Value)) || bytes.Contains(data, []byte(testPassword)) {
		t.Fatal("login leaked a credential")
	}
	var s Session
	mustOK(t, json.Unmarshal(data, &s))
	equal(t, s.User, u)
	if s.CSRFToken == "" {
		t.Fatal("missing CSRF token")
	}
	s.Token = cookie.Value
	resp, err = client.Get(srv.URL + "/api/auth/me")
	mustOK(t, err)
	if !bytes.Equal(data, readResponse(t, resp, 200)) {
		t.Fatal("session did not round-trip")
	}
	r, err := http.NewRequest("POST", srv.URL+"/api/auth/logout", nil)
	mustOK(t, err)
	r.Header.Set("Origin", srv.URL)
	r.Header.Set("X-CSRF-Token", s.CSRFToken)
	resp, err = client.Do(r)
	mustOK(t, err)
	readResponse(t, resp, 204)
	equal(t, resp.Cookies()[0].MaxAge, -1)
	checkRevoked(t, a, ch, s)
	wantErr(t, a.Logout(t.Context(), s.Token), ErrUnauthenticated)
	equal(t, len(ch), 0)
	resp, err = client.Get(srv.URL + "/api/auth/me")
	mustOK(t, err)
	readResponse(t, resp, 401)
	me := a.RequireAuth(http.HandlerFunc(a.MeHandler))
	equal(t, serveTest(me, authedRequest("GET", "/api/auth/me", s)).Code, 401)
	wantEvents(t, a.db, AuditUserCreated, AuditLoginOK, AuditLogout)
}

func TestMalformedLoginAndUnknownErrorsStayRedacted(t *testing.T) {
	a := testAuth(t)
	for _, body := range []string{`{`, `{} {}`, `{"token":"unexpected"}`, strings.Repeat(" ", 1<<20) + `{}`} {
		r := httptest.NewRequest("POST", "/api/auth/login", strings.NewReader(body))
		w := serveTest(http.HandlerFunc(a.LoginHandler), r)
		equal(t, w.Code, 400)
		equal(t, w.Body.String(), "{\"error\":\"invalid_json\"}\n")
	}
	for err, status := range map[error]int{ErrInvalidRecord: 400, ErrInvalidPreferences: 400, ErrPasswordLength: 400, errors.New(testPassword): 500} {
		w := httptest.NewRecorder()
		WriteAuthError(w, err)
		equal(t, w.Code, status)
		if strings.Contains(w.Body.String(), testPassword) {
			t.Fatal("reflected internal error")
		}
	}
	wantEvents(t, a.db)
}

func TestAuditEventMatrix(t *testing.T) {
	want := strings.Fields(`login_ok login_unknown login_bad_password login_disabled login_rate_limited logout
	 rbac_denied hard_red_stop hint_queued hint_reconciled annotation_added proposal_added proposal_promoted
	 verdict_recorded budget_updated stage_started stage_stopped stage_restarted child_run_scaffolded
	 user_created user_updated user_disabled user_password_changed prefs_updated`)
	db := openTestDB(t, studioDBPath(t))
	for _, event := range want {
		e := AuditEntry{Event: AuditEvent(event)}
		if strings.HasPrefix(event, "hint_") {
			e.RunID = "run-1"
			e.HintID = "h_" + strings.Repeat("0", 24)
			if event == "hint_reconciled" {
				e.HintID = "h_" + strings.Repeat("1", 24)
			}
		}
		mustOK(t, db.AppendAudit(t.Context(), e))
	}
	var got []AuditEvent
	for _, e := range auditItems(t, db) {
		got = append(got, e.Event)
	}
	if !slices.Equal(got, auditEvents) {
		t.Fatalf("unexpected events: %v", got)
	}
}
