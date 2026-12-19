package studio

import (
	"bytes"
	"context"
	"crypto/sha256"
	"database/sql"
	"encoding/base64"
	"encoding/json"
	"errors"
	"fmt"
	"net/http"
	"net/http/httptest"
	"net/netip"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"golang.org/x/crypto/argon2"
)

const testPassword = "fixture passphrase only"

var testIP = netip.MustParseAddr("192.0.2.8")

func createTestUser(t *testing.T, a *Auth, login string, role Role) User {
	t.Helper()
	u, err := a.CreateUser(t.Context(), 0, NewUser{Login: login, Role: role, Password: testPassword})
	mustOK(t, err)
	return u
}

func testLogin(t *testing.T, a *Auth, u User) Session {
	t.Helper()
	s, err := a.Login(t.Context(), u.Login, testPassword, testIP)
	mustOK(t, err)
	equal(t, s.User, u)
	return s
}

func loginRequest(login, password string) *http.Request {
	body := fmt.Sprintf(`{"login":%q,"password":%q}`, login, password)
	return httptest.NewRequest(http.MethodPost, "https://studio.test/api/auth/login", strings.NewReader(body))
}

func callLogin(a *Auth, login, password string) *httptest.ResponseRecorder {
	w := httptest.NewRecorder()
	a.LoginHandler(w, loginRequest(login, password))
	return w
}

func TestArgonPHCAndByteBoundaries(t *testing.T) {
	ctx := t.Context()
	for _, bad := range []string{"", strings.Repeat("x", 11), strings.Repeat("é", 129)} {
		_, err := HashPassword(ctx, bad)
		wantErr(t, err, ErrPasswordLength)
	}
	for _, pass := range []string{strings.Repeat("é", 6), strings.Repeat("x", 256)} {
		phc, err := HashPassword(ctx, pass)
		mustOK(t, err)
		if !strings.HasPrefix(phc, "$argon2id$v=19$m=65536,t=3,p=1$") {
			t.Fatal("nonstandard PHC parameters")
		}
		salt, key, ok := parsePHC(phc)
		equal(t, ok, true)
		equal(t, len(salt), 16)
		equal(t, len(key), 32)
		if !bytes.Equal(key, argon2.IDKey([]byte(pass), salt, 3, 65536, 1, 32)) {
			t.Fatal("PHC differs from pinned Argon2id derivation")
		}
		match, err := VerifyPassword(ctx, phc, pass)
		mustOK(t, err)
		equal(t, match, true)
	}
}

func TestPasswordSaltAndFailClosedVerification(t *testing.T) {
	ctx := t.Context()
	first, err := HashPassword(ctx, testPassword)
	mustOK(t, err)
	second, err := HashPassword(ctx, testPassword)
	mustOK(t, err)
	if first == second {
		t.Fatal("salt reuse")
	}
	for _, bad := range []string{"", strings.Replace(first, "65536", "99999", 1), phcPrefix + "!" + first[len(phcPrefix)+1:]} {
		ok, err := VerifyPassword(ctx, bad, testPassword)
		mustOK(t, err)
		equal(t, ok, false)
	}
	for _, bad := range []string{"different test value", "short", strings.Repeat("x", 257)} {
		ok, err := VerifyPassword(ctx, first, bad)
		mustOK(t, err)
		equal(t, ok, false)
	}
	cancelled, cancel := context.WithCancel(ctx)
	cancel()
	_, err = HashPassword(cancelled, testPassword)
	wantErr(t, err, context.Canceled)
}

func TestArgonSaturation50RequestsAlsoGatesUnknownAndDisabled(t *testing.T) {
	a := testAuth(t)
	createTestUser(t, a, "known", RoleOwner)
	disabled := createTestUser(t, a, "disabled", RoleAdvisor)
	off := true
	_, err := a.UpdateUser(t.Context(), 0, disabled.ID, UserPatch{Disabled: &off})
	mustOK(t, err)
	equal(t, cap(argonSlots), 4)
	equal(t, len(argonSlots), 0)
	for range 4 {
		argonSlots <- struct{}{}
	}
	defer func() {
		for range 4 {
			<-argonSlots
		}
	}()
	var wg sync.WaitGroup
	for i := range 50 {
		wg.Go(func() {
			login := []string{"known", "disabled", "not-found"}[i%3]
			start := time.Now()
			w := callLogin(a, login, testPassword)
			if w.Code != 503 || w.Header().Get("Retry-After") != "2" || time.Since(start) < 2*time.Second {
				t.Errorf("unexpected response while saturated: %s status %d", login, w.Code)
			}
		})
	}
	_, err = HashPassword(t.Context(), testPassword)
	wantErr(t, err, ErrAuthBusy)
	wg.Wait()
	wantEvents(t, a.db, AuditUserCreated, AuditUserCreated, AuditUserDisabled)
}

func TestLoginUniformHTTPFailureDistinctAudit(t *testing.T) {
	a := testAuth(t)
	owner := createTestUser(t, a, "owner", RoleOwner)
	reader := createTestUser(t, a, "reader", RoleAdvisor)
	off := true
	_, err := a.UpdateUser(t.Context(), owner.ID, reader.ID, UserPatch{Disabled: &off})
	mustOK(t, err)
	for _, attempt := range [][2]string{{"unknown", testPassword}, {owner.Login, "wrong passphrase"}, {reader.Login, testPassword}, {reader.Login, "bad"}} {
		w := callLogin(a, attempt[0], attempt[1])
		equal(t, w.Code, 401)
		equal(t, w.Body.String(), "{\"error\":\"invalid_credentials\"}\n")
		equal(t, len(w.Result().Cookies()), 0)
	}
	w := callLogin(a, owner.Login, testPassword)
	equal(t, w.Code, 200)
	wantEvents(t, a.db, AuditUserCreated, AuditUserCreated, AuditUserDisabled, AuditLoginUnknown,
		AuditLoginBadPassword, AuditLoginDisabled, AuditLoginDisabled, AuditLoginOK)
	items := auditItems(t, a.db)
	equal(t, items[3].ActorID, int64(0))
	equal(t, items[4].ActorID, owner.ID)
	equal(t, items[5].ActorID, reader.ID)
}

func TestLoginWindowUsesRightmostHopAndSlides(t *testing.T) {
	a := testAuth(t)
	a.options.TrustProxyLoopback = true
	start := time.Unix(100000, 0)
	now := start
	a.now = func() time.Time { return now }
	attempt := func(spoof int, login string) *httptest.ResponseRecorder {
		r := loginRequest(login, testPassword)
		r.RemoteAddr = "127.0.0.1:8000"
		r.Header.Set("X-Forwarded-For", fmt.Sprintf("198.51.100.%d, %s", spoof, testIP))
		w := httptest.NewRecorder()
		a.LoginHandler(w, r)
		return w
	}
	for i := range 5 {
		now = start.Add(time.Duration(i) * time.Second)
		equal(t, attempt(i, "missing").Code, 401)
	}
	now = now.Add(250 * time.Millisecond)
	limited := attempt(99, "missing")
	equal(t, limited.Code, 429)
	equal(t, limited.Header().Get("Retry-After"), "296")
	equal(t, attempt(100, "another").Code, 401)
	now = start.Add(5 * time.Minute)
	equal(t, attempt(101, "missing").Code, 401)
	limited = attempt(102, "missing")
	equal(t, limited.Code, 429)
	equal(t, limited.Header().Get("Retry-After"), "1")
	wantEvents(t, a.db, AuditLoginUnknown, AuditLoginUnknown, AuditLoginUnknown, AuditLoginUnknown, AuditLoginUnknown,
		AuditLoginRateLimited, AuditLoginUnknown, AuditLoginUnknown, AuditLoginRateLimited)
}

func TestIPWindowAndRetryAfterAcrossLogins(t *testing.T) {
	a := testAuth(t)
	now := time.Unix(100000, 0)
	a.now = func() time.Time { return now }
	for i := range 20 {
		key := loginKey{testIP, sha256.Sum256([]byte(fmt.Sprintf("user%d", i)))}
		equal(t, a.limiter.check(key, now, true), time.Duration(0))
	}
	r := loginRequest("fresh", testPassword)
	r.RemoteAddr = testIP.String() + ":321"
	w := httptest.NewRecorder()
	a.LoginHandler(w, r)
	equal(t, w.Code, 429)
	equal(t, w.Header().Get("Retry-After"), "300")
	wantEvents(t, a.db, AuditLoginRateLimited)
	_, err := a.Login(t.Context(), "fresh", testPassword, netip.MustParseAddr("192.0.2.9"))
	wantErr(t, err, ErrInvalidCredentials)
	now = now.Add(5 * time.Minute)
	_, err = a.Login(t.Context(), "fresh", testPassword, testIP)
	wantErr(t, err, ErrInvalidCredentials)
	equal(t, len(a.limiter.byIP), 1)
}

func TestConcurrentFailuresCannotOverfillWindow(t *testing.T) {
	var limiter loginLimiter
	key := loginKey{testIP, sha256.Sum256([]byte("reader"))}
	now := time.Now()
	var wg sync.WaitGroup
	var accepted atomic.Int32
	for range 50 {
		wg.Go(func() {
			if limiter.check(key, now, true) == 0 {
				accepted.Add(1)
			}
		})
	}
	wg.Wait()
	equal(t, accepted.Load(), int32(5))
	equal(t, limiter.check(key, now.Add(4*time.Minute), false), time.Minute)
	equal(t, limiter.check(key, now.Add(5*time.Minute), false), time.Duration(0))
}

func TestClientIPTrustsOnlyRightmostLoopbackHop(t *testing.T) {
	for _, c := range []struct {
		peer  string
		trust bool
		xff   []string
		want  string
	}{
		{"127.0.0.1:80", false, []string{"192.0.2.7"}, "127.0.0.1"},
		{"192.0.2.1:80", true, []string{"198.51.100.1"}, "192.0.2.1"},
		{"[::1]:80", true, []string{"192.0.2.3, 2001:db8::2"}, "2001:db8::2"},
		{"127.0.0.1:80", true, []string{"192.0.2.1", "192.0.2.2, 192.0.2.3"}, "192.0.2.3"},
		{"127.0.0.1:80", true, []string{"192.0.2.1, invalid"}, "127.0.0.1"},
		{"127.0.0.1:80", true, []string{"192.0.2.1, "}, "127.0.0.1"},
		{"127.0.0.1:80", true, []string{"::ffff:192.0.2.1"}, "192.0.2.1"},
		{"127.0.0.1", true, nil, "127.0.0.1"},
	} {
		r := httptest.NewRequest("POST", "/", nil)
		r.RemoteAddr = c.peer
		for _, v := range c.xff {
			r.Header.Add("X-Forwarded-For", v)
		}
		equal(t, ClientIP(r, c.trust).String(), c.want)
	}
}

func TestSessionHashedAtRestIdleAndAbsoluteExpiry(t *testing.T) {
	a := testAuth(t)
	u := createTestUser(t, a, "reader", RoleAdvisor)
	now := time.Unix(100000, 0)
	a.now = func() time.Time { return now }
	idle := testLogin(t, a, u)
	active := testLogin(t, a, u)
	if idle.Token == active.Token || idle.CSRFToken == active.CSRFToken || idle.Token == idle.CSRFToken {
		t.Fatal("token reuse")
	}
	raw, err := base64.RawURLEncoding.DecodeString(idle.Token)
	mustOK(t, err)
	equal(t, len(raw), 32)
	digest := sha256.Sum256([]byte(idle.Token))
	var count int
	mustOK(t, a.db.sql.QueryRow("SELECT count(*) FROM sessions WHERE token_hash=?", digest[:]).Scan(&count))
	equal(t, count, 1)
	ctx := t.Context()
	for halfDay := 1; halfDay < 14; halfDay++ {
		now = now.Add(12 * time.Hour)
		s, err := a.Session(ctx, active.Token)
		mustOK(t, err)
		if s != active {
			t.Fatal("touch changed session identity")
		}
		if halfDay == 2 {
			_, err = a.Session(ctx, idle.Token)
			wantErr(t, err, ErrUnauthenticated)
		}
	}
	now = now.Add(12 * time.Hour)
	_, err = a.Session(ctx, active.Token)
	wantErr(t, err, ErrUnauthenticated)
	_, err = a.Session(ctx, "short")
	wantErr(t, err, ErrUnauthenticated)
	audit, err := json.Marshal(auditItems(t, a.db))
	mustOK(t, err)
	for _, secret := range []string{testPassword, phcPrefix, idle.Token, idle.CSRFToken, active.Token, active.CSRFToken} {
		if bytes.Contains(audit, []byte(secret)) {
			t.Fatal("credential in audit log")
		}
	}
}

func TestLastOwnerGuardAndValidation(t *testing.T) {
	a := testAuth(t)
	ctx := t.Context()
	u := createTestUser(t, a, "owner", RoleOwner)
	advisor, invalid, off := RoleAdvisor, Role("superuser"), true
	for _, patch := range []UserPatch{{Role: &advisor}, {Disabled: &off}} {
		_, err := a.UpdateUser(ctx, u.ID, u.ID, patch)
		wantErr(t, err, ErrLastOwner)
		w := httptest.NewRecorder()
		WriteAuthError(w, err)
		equal(t, w.Code, 409)
	}
	for _, patch := range []UserPatch{{}, {Role: &invalid}} {
		_, err := a.UpdateUser(ctx, u.ID, u.ID, patch)
		wantErr(t, err, ErrInvalidRecord)
	}
	_, err := a.CreateUser(ctx, u.ID, NewUser{Login: "not valid", Role: RoleOwner, Password: testPassword})
	wantErr(t, err, ErrInvalidRecord)
	_, err = a.CreateUser(ctx, u.ID, NewUser{Login: "test", Role: RoleAdvisor, Password: "short"})
	wantErr(t, err, ErrPasswordLength)
	got, err := a.db.UserByLogin(ctx, u.Login)
	mustOK(t, err)
	equal(t, got, u)
	wantEvents(t, a.db, AuditUserCreated)
}

func TestConcurrentLastOwnerGuardAcrossHandles(t *testing.T) {
	path := studioDBPath(t)
	a := NewAuth(openTestDB(t, path), AuthOptions{})
	b := NewAuth(openTestDB(t, path), AuthOptions{})
	u := createTestUser(t, a, "first", RoleOwner)
	v := createTestUser(t, b, "second", RoleOwner)
	start := make(chan struct{})
	out := make(chan error, 2)
	ctx := t.Context()
	off, advisor := true, RoleAdvisor
	go func() { <-start; _, err := a.UpdateUser(ctx, 0, u.ID, UserPatch{Disabled: &off}); out <- err }()
	go func() { <-start; _, err := b.UpdateUser(ctx, 0, v.ID, UserPatch{Role: &advisor}); out <- err }()
	close(start)
	results := []error{<-out, <-out}
	if !slices.Contains(results, nil) || !slices.Contains(results, ErrLastOwner) {
		t.Fatalf("concurrent updates: %v", results)
	}
	users, err := a.db.Users(ctx)
	mustOK(t, err)
	if users[0].enabledOwner() == users[1].enabledOwner() {
		t.Fatal("expected one enabled owner")
	}
}

func TestStalePasswordCheckCannotCreateSession(t *testing.T) {
	a := testAuth(t)
	ctx := t.Context()
	u := createTestUser(t, a, "reader", RoleAdvisor)
	old, err := a.db.credentials(ctx, u.Login)
	mustOK(t, err)
	off := true
	_, err = a.UpdateUser(ctx, 0, u.ID, UserPatch{Disabled: &off})
	mustOK(t, err)
	s := Session{Token: randomToken(), CSRFToken: randomToken()}
	wantErr(t, a.db.startSession(ctx, old, s, time.Now()), sql.ErrNoRows)
	wantErr(t, a.staleLogin(ctx, loginKey{ip: testIP}, old), ErrInvalidCredentials)
	off = false
	_, err = a.UpdateUser(ctx, 0, u.ID, UserPatch{Disabled: &off})
	mustOK(t, err)
	wantErr(t, a.db.startSession(ctx, old, s, time.Now()), sql.ErrNoRows)
	_, err = a.Session(ctx, s.Token)
	wantErr(t, err, ErrUnauthenticated)
	wantEvents(t, a.db, AuditUserCreated, AuditUserDisabled, AuditLoginDisabled, AuditUserUpdated)
}

func checkPreferences(t *testing.T, got, want AppearancePreferences) {
	t.Helper()
	equal(t, got.Preset, want.Preset)
	equal(t, got.SurfaceTone, want.SurfaceTone)
	equal(t, got.Accent, want.Accent)
	equal(t, got.Contrast, want.Contrast)
	equal(t, got.ActiveThemeID, want.ActiveThemeID)
	if !slices.Equal(got.CustomThemes, want.CustomThemes) {
		t.Fatal("saved themes differ")
	}
}

func TestAppearanceLegacy(t *testing.T) {
	for _, tc := range [][4]string{{"orca-obsidian", "emerald", "dark", "neutral"}, {"graphite", "neutral", "dark", "neutral"},
		{"high-contrast", "sage", "dark", "sage"}, {"warm-paper", "amber", "light", "ochre"}} {
		var p AppearancePreferences
		data := fmt.Sprintf(`{"preset":%q,"surface_tone":1,"accent":%q,"contrast":"high"}`, tc[0], tc[1])
		mustOK(t, json.Unmarshal([]byte(data), &p))
		checkPreferences(t, p, AppearancePreferences{Preset: tc[2], SurfaceTone: 1, Accent: tc[3], Contrast: "high"})
	}
}

func TestCustomThemes(t *testing.T) {
	p := AppearancePreferences{Preset: "light", Accent: "#fa01Ab", Contrast: "crisp", ActiveThemeID: "id0"}
	for i := range 12 {
		p.CustomThemes = append(p.CustomThemes, CustomTheme{fmt.Sprintf("id%d", i), fmt.Sprintf("Paper %d", i), "light", 0, p.Accent, p.Contrast})
	}
	for _, accent := range []string{"neutral", "stone", "ochre", "slate", "terracotta", "sage", "#fa01Ab"} {
		p.Accent, p.CustomThemes[0].Accent = accent, accent
		data, err := json.Marshal(p)
		mustOK(t, err)
		var got AppearancePreferences
		mustOK(t, json.Unmarshal(data, &got))
		checkPreferences(t, got, p)
	}
	data, err := json.Marshal(p)
	mustOK(t, err)
	for _, pair := range [][2]string{{"id1\"", "id0\""}, {"id0", "dangling"}, {"id1\"", "../bad\""}, {"Paper 0", "  "},
		{"Paper 0", `bad\nname`}, {"Paper 0", strings.Repeat("A", 65)}, {`"base":"light"`, `"base":"graphite"`},
		{`"base":"light",`, `"base":"light","extra":1,`}, {`"base":"light","surface_tone":0`, `"base":"light"`},
		{`"base":"light","surface_tone":0`, `"base":"light","surface_tone":3`}, {`"#fa01Ab"`, `"#123"`},
		{"#fa01Ab", "#fa01Ab00"}, {"#fa01Ab", "#zzzzzz"}, {"#fa01Ab", "emerald"}, {"#fa01Ab", "amber"}} {
		var got AppearancePreferences
		wantErr(t, json.Unmarshal([]byte(strings.Replace(string(data), pair[0], pair[1], 1)), &got), ErrInvalidPreferences)
	}
	p.CustomThemes = append(p.CustomThemes, CustomTheme{"extra", "Extra", "dark", 2, "slate", "high"})
	wantErr(t, p.Validate(), ErrInvalidPreferences)
}

func TestAppearancePreferencesJSON(t *testing.T) {
	const good = `{"preset":"graphite","surface_tone":0,"accent":"sage","contrast":"standard"}`
	for _, pair := range [][2]string{{"graphite", "unknown"}, {":0", ":3"}, {":0", ":-3"}, {":0", ":null"}, {":0", ":0.1"},
		{`"surface_tone":0,`, ""}, {"sage", "red"}, {"standard", "low"}, {"}", `,"theme":"a"}`}} {
		var p AppearancePreferences
		err := json.Unmarshal([]byte(strings.Replace(good, pair[0], pair[1], 1)), &p)
		if !errors.Is(err, ErrInvalidPreferences) {
			t.Errorf("invalid preference %v accepted: %v", pair, err)
		}
	}
}
