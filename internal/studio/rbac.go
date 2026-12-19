package studio

import (
	"context"
	"crypto/subtle"
	"database/sql"
	"encoding/json"
	"errors"
	"io"
	"log"
	"net/http"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"time"
)

type Role string

const (
	RoleOwner         Role = "owner"
	RoleAdvisor       Role = "advisor"
	SessionCookieName      = "studio_session"
)

var ErrForbidden = errors.New("access denied")

func (role Role) valid() bool     { return role == RoleOwner || role == RoleAdvisor }
func (u User) enabledOwner() bool { return u.Role == RoleOwner && !u.Disabled }

func checkActor(ctx context.Context, tx *sql.Tx, id int64, ownerOnly bool) error {
	u, err := userByID(ctx, tx, id)
	if errors.Is(err, sql.ErrNoRows) {
		return ErrForbidden
	}
	if err != nil {
		return err
	}
	if u.Disabled || !u.Role.valid() || (ownerOnly && u.Role != RoleOwner) {
		return ErrForbidden
	}
	return nil
}

func checkAdmin(ctx context.Context, tx *sql.Tx, id int64) error {
	if id == 0 {
		return nil
	} // Local CLI only.
	return checkActor(ctx, tx, id, true)
}

// RevokeNotifier closes live event streams after the revocation commits.
type RevokeNotifier interface{ RevokeUser(userID int64) }

type AuditEvent string

const (
	AuditLoginOK             AuditEvent = "login_ok"
	AuditLoginUnknown        AuditEvent = "login_unknown"
	AuditLoginBadPassword    AuditEvent = "login_bad_password"
	AuditLoginDisabled       AuditEvent = "login_disabled"
	AuditLoginRateLimited    AuditEvent = "login_rate_limited"
	AuditLogout              AuditEvent = "logout"
	AuditRBACDenied          AuditEvent = "rbac_denied"
	AuditHardRedStop         AuditEvent = "hard_red_stop"
	AuditHintQueued          AuditEvent = "hint_queued"
	AuditHintReconciled      AuditEvent = "hint_reconciled"
	AuditAnnotationAdded     AuditEvent = "annotation_added"
	AuditProposalAdded       AuditEvent = "proposal_added"
	AuditProposalPromoted    AuditEvent = "proposal_promoted"
	AuditVerdictRecorded     AuditEvent = "verdict_recorded"
	AuditBudgetUpdated       AuditEvent = "budget_updated"
	AuditStageStarted        AuditEvent = "stage_started"
	AuditStageStopped        AuditEvent = "stage_stopped"
	AuditStageRestarted      AuditEvent = "stage_restarted"
	AuditChildRunScaffolded  AuditEvent = "child_run_scaffolded"
	AuditUserCreated         AuditEvent = "user_created"
	AuditUserUpdated         AuditEvent = "user_updated"
	AuditUserDisabled        AuditEvent = "user_disabled"
	AuditUserPasswordChanged AuditEvent = "user_password_changed"
	AuditPrefsUpdated        AuditEvent = "prefs_updated"
)

var auditEvents = []AuditEvent{
	AuditLoginOK, AuditLoginUnknown, AuditLoginBadPassword, AuditLoginDisabled, AuditLoginRateLimited,
	AuditLogout, AuditRBACDenied, AuditHardRedStop, AuditHintQueued, AuditHintReconciled,
	AuditAnnotationAdded, AuditProposalAdded, AuditProposalPromoted, AuditVerdictRecorded,
	AuditBudgetUpdated, AuditStageStarted, AuditStageStopped, AuditStageRestarted, AuditChildRunScaffolded,
	AuditUserCreated, AuditUserUpdated, AuditUserDisabled, AuditUserPasswordChanged, AuditPrefsUpdated,
}

var hintIDPattern = regexp.MustCompile(`^h_[0-9a-f]{24}$`)

// Deliberately no free-form message, login, submitted body, headers or URL.
// Actor zero is an unknown principal or the local administrator.
type AuditEntry struct {
	ID        int64      `json:"id"`
	CreatedAt int64      `json:"created_at"`
	Event     AuditEvent `json:"event"`
	ActorID   int64      `json:"actor_id,omitempty"`
	TargetID  int64      `json:"target_id,omitempty"`
	RunID     string     `json:"run_id,omitempty"`
	HintID    string     `json:"hint_id,omitempty"`
}

func (e AuditEntry) valid() bool {
	if !slices.Contains(auditEvents, e.Event) {
		return false
	}
	if e.RunID != "" && !runIDPattern.MatchString(e.RunID) {
		return false
	}
	if e.Event == AuditHintQueued || e.Event == AuditHintReconciled {
		return e.RunID != "" && hintIDPattern.MatchString(e.HintID)
	}
	return e.HintID == ""
}

type auditWriter interface {
	ExecContext(context.Context, string, ...any) (sql.Result, error)
}

// The unique hint index spans both queued and reconciled events. Retries
// cannot create two audit rows, and unrelated constraint failures propagate.
func writeAudit(ctx context.Context, writer auditWriter, e AuditEntry) error {
	if !e.valid() {
		return ErrInvalidRecord
	}
	_, err := writer.ExecContext(ctx, `INSERT INTO audit_log(event,actor_id,target_id,run_id,hint_id)
	 VALUES(?,nullif(?,0),?,?,?) ON CONFLICT(hint_id) WHERE hint_id<>'' DO NOTHING`,
		e.Event, e.ActorID, e.TargetID, e.RunID, e.HintID)
	return err
}

func (db *DB) AppendAudit(ctx context.Context, e AuditEntry) error {
	return writeAudit(ctx, db.sql, e)
}

func (db *DB) AuditLog(ctx context.Context, afterID int64, limit int) ([]AuditEntry, error) {
	if limit < 1 || limit > 1000 || afterID < 0 {
		return nil, ErrInvalidRecord
	}
	rows, err := db.sql.QueryContext(ctx, `SELECT id,created_at,event,coalesce(actor_id,0),target_id,run_id,hint_id
	 FROM audit_log WHERE id>? ORDER BY id LIMIT ?`, afterID, limit)
	return collect(rows, err, func(r *sql.Rows, e *AuditEntry) error {
		return r.Scan(&e.ID, &e.CreatedAt, &e.Event, &e.ActorID, &e.TargetID, &e.RunID, &e.HintID)
	})
}

type sessionContextKey struct{}

func RequestSession(r *http.Request) (Session, bool) {
	s, ok := r.Context().Value(sessionContextKey{}).(Session)
	return s, ok
}

// RequireAuth is for shared API routes. Register only health and login outside
// the authenticated wrappers. Every method other than GET also goes through CSRF.
func (a *Auth) RequireAuth(next http.Handler) http.Handler {
	return a.requireAuth(a.requireCSRF(next))
}

func (a *Auth) RequireOwner(next http.Handler) http.Handler {
	return a.RequireAuth(a.requireOwner(next))
}

func (a *Auth) requireAuth(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		cookies := r.CookiesNamed(SessionCookieName)
		if len(cookies) != 1 {
			WriteAuthError(w, ErrUnauthenticated)
			return
		}
		s, err := a.Session(r.Context(), cookies[0].Value)
		if err != nil {
			WriteAuthError(w, err)
			return
		}
		if !s.User.Role.valid() {
			WriteAuthError(w, ErrUnauthenticated)
			return
		}
		ctx := context.WithValue(r.Context(), sessionContextKey{}, s)
		next.ServeHTTP(w, r.WithContext(ctx))
	})
}

func (a *Auth) requireOwner(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		s, ok := RequestSession(r)
		if !ok || !s.User.enabledOwner() {
			a.auditDenial(r, AuditEntry{Event: AuditRBACDenied, ActorID: s.User.ID})
			WriteAuthError(w, ErrForbidden)
			return
		}
		next.ServeHTTP(w, r)
	})
}

func (a *Auth) validOrigin(r *http.Request) bool {
	origins := r.Header.Values("Origin")
	if len(origins) != 1 || r.Host == "" {
		return false
	}
	origin := origins[0]
	switch origin {
	case "tauri://localhost", "http://tauri.localhost", "https://tauri.localhost":
		return true
	}
	scheme := "http://"
	if r.TLS != nil || a.trustedHTTPS(r) {
		scheme = "https://"
	}
	return strings.EqualFold(origin, scheme+r.Host)
}

func (a *Auth) trustedHTTPS(r *http.Request) bool {
	protos := r.Header.Values("X-Forwarded-Proto")
	return a.options.TrustProxyLoopback && remoteIP(r).IsLoopback() && len(protos) == 1 && protos[0] == "https"
}

func validCSRF(r *http.Request) bool {
	s, ok := RequestSession(r)
	tokens := r.Header.Values("X-CSRF-Token")
	return ok && s.CSRFToken != "" && len(tokens) == 1 && subtle.ConstantTimeCompare([]byte(tokens[0]), []byte(s.CSRFToken)) == 1
}

func (a *Auth) requireCSRF(next http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet && (!validCSRF(r) || !a.validOrigin(r)) {
			authError(w, http.StatusForbidden, "csrf_denied")
			return
		}
		next.ServeHTTP(w, r)
	})
}

func (a *Auth) auditDenial(r *http.Request, e AuditEntry) {
	// A disconnect must not erase a denial. Fail closed even on storage errors.
	ctx, cancel := context.WithTimeout(context.WithoutCancel(r.Context()), 5*time.Second)
	defer cancel()
	if err := a.db.AppendAudit(ctx, e); err != nil {
		log.Print("studio: cannot persist access denial")
	}
}

// HardRedStop is registered as a shared authenticated endpoint. There is no
// owner exception and no dispatch path to a signer, runner or publisher.
func (a *Auth) HardRedStop(w http.ResponseWriter, r *http.Request) {
	s, _ := RequestSession(r)
	e := AuditEntry{Event: AuditHardRedStop, ActorID: s.User.ID}
	if id := r.PathValue("id"); runIDPattern.MatchString(id) {
		e.RunID = id
	}
	a.auditDenial(r, e)
	authError(w, http.StatusForbidden, "hard_red_stop")
}

func (a *Auth) setCookie(w http.ResponseWriter, r *http.Request, token string) {
	insecure := a.options.InsecureDevCookie && remoteIP(r).IsLoopback() && r.TLS == nil && !a.trustedHTTPS(r)
	cookie := &http.Cookie{Name: SessionCookieName, Value: token, Path: "/", HttpOnly: true, Secure: !insecure,
		SameSite: http.SameSiteLaxMode, MaxAge: int(absoluteTTL / time.Second)}
	if token == "" {
		cookie.MaxAge = -1
	}
	http.SetCookie(w, cookie)
}

func (a *Auth) LoginHandler(w http.ResponseWriter, r *http.Request) {
	var input struct {
		Login    string `json:"login"`
		Password string `json:"password"`
	}
	dec := json.NewDecoder(http.MaxBytesReader(w, r.Body, 1<<20))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&input); err != nil || dec.Decode(new(any)) != io.EOF {
		authError(w, http.StatusBadRequest, "invalid_json")
		return
	}
	ip := ClientIP(r, a.options.TrustProxyLoopback)
	s, err := a.Login(r.Context(), input.Login, input.Password, ip)
	if err != nil {
		WriteAuthError(w, err)
		return
	}
	a.setCookie(w, r, s.Token)
	writeSession(w, s)
}

func writeSession(w http.ResponseWriter, s Session) {
	w.Header().Set("Content-Type", "application/json")
	w.Header().Set("Cache-Control", "no-store")
	json.NewEncoder(w).Encode(s)
}

func (a *Auth) MeHandler(w http.ResponseWriter, r *http.Request) {
	s, ok := RequestSession(r)
	if !ok {
		WriteAuthError(w, ErrUnauthenticated)
		return
	}
	writeSession(w, s)
}

func (a *Auth) LogoutHandler(w http.ResponseWriter, r *http.Request) {
	s, ok := RequestSession(r)
	if !ok {
		WriteAuthError(w, ErrUnauthenticated)
		return
	}
	if err := a.Logout(r.Context(), s.Token); err != nil {
		WriteAuthError(w, err)
		return
	}
	a.setCookie(w, r, "")
	w.WriteHeader(http.StatusNoContent)
}

func authError(w http.ResponseWriter, status int, code string) {
	w.Header().Set("Content-Type", "application/json")
	w.Header().Set("Cache-Control", "no-store")
	w.WriteHeader(status)
	json.NewEncoder(w).Encode(map[string]string{"error": code})
}

// WriteAuthError maps domain errors without reflecting database errors or input.
func WriteAuthError(w http.ResponseWriter, err error) {
	var limited *RateLimitError
	switch {
	case errors.As(err, &limited):
		seconds := max(1, int((limited.RetryAfter+time.Second-1)/time.Second))
		w.Header().Set("Retry-After", strconv.Itoa(seconds))
		authError(w, http.StatusTooManyRequests, "login_rate_limited")
	case errors.Is(err, ErrAuthBusy):
		w.Header().Set("Retry-After", "2")
		authError(w, http.StatusServiceUnavailable, "auth_busy")
	case errors.Is(err, ErrInvalidCredentials):
		authError(w, http.StatusUnauthorized, "invalid_credentials")
	case errors.Is(err, ErrUnauthenticated):
		authError(w, http.StatusUnauthorized, "unauthenticated")
	case errors.Is(err, ErrForbidden):
		authError(w, http.StatusForbidden, "rbac_denied")
	case errors.Is(err, ErrLastOwner):
		authError(w, http.StatusConflict, "last_owner")
	case errors.Is(err, ErrPasswordLength):
		authError(w, http.StatusBadRequest, "invalid_password_length")
	case errors.Is(err, ErrInvalidPreferences):
		authError(w, http.StatusBadRequest, "invalid_preferences")
	case errors.Is(err, ErrInvalidRecord):
		authError(w, http.StatusBadRequest, "invalid_record")
	default:
		authError(w, http.StatusInternalServerError, "internal_error")
	}
}
