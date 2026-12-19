package studio

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"database/sql"
	"encoding/base64"
	"encoding/json"
	"errors"
	"net/http"
	"net/netip"
	"regexp"
	"slices"
	"strings"
	"sync"
	"time"

	"golang.org/x/crypto/argon2"
)

const (
	phcPrefix           = "$argon2id$v=19$m=65536,t=3,p=1$"
	saltBytes           = 16
	keyBytes            = 32
	argonWait           = 2 * time.Second
	idleTTL             = 24 * time.Hour
	absoluteTTL         = 7 * 24 * time.Hour
	failureWindow       = 5 * time.Minute
	maxFailuresPerLogin = 5
	maxFailuresPerIP    = 20
)

var (
	ErrAuthBusy           = errors.New("password verification busy")
	ErrPasswordLength     = errors.New("password must be 12 to 256 bytes")
	ErrInvalidCredentials = errors.New("invalid credentials")
	ErrUnauthenticated    = errors.New("authentication required")
	ErrLastOwner          = errors.New("cannot disable or demote the last enabled owner")
	ErrInvalidPreferences = errors.New("invalid appearance preferences")
	loginPattern          = regexp.MustCompile(`^[a-zA-Z0-9][a-zA-Z0-9._@+-]{0,127}$`)
	// A process-wide gate also covers account creation and password changes.
	argonSlots = make(chan struct{}, 4)
	dummyPHC   = encodePHC(make([]byte, saltBytes), make([]byte, keyBytes))
)

func validPasswordLength(password string) bool { return len(password) >= 12 && len(password) <= 256 }

func deriveKey(ctx context.Context, password string, salt []byte) ([]byte, error) {
	timer := time.NewTimer(argonWait)
	defer timer.Stop()
	select {
	case argonSlots <- struct{}{}:
		defer func() { <-argonSlots }()
	case <-timer.C:
		return nil, ErrAuthBusy
	case <-ctx.Done():
		return nil, ctx.Err()
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	return argon2.IDKey([]byte(password), salt, 3, 65536, 1, keyBytes), nil
}

func encodePHC(salt, key []byte) string {
	return phcPrefix + base64.RawStdEncoding.EncodeToString(salt) + "$" + base64.RawStdEncoding.EncodeToString(key)
}

func HashPassword(ctx context.Context, password string) (string, error) {
	if !validPasswordLength(password) {
		return "", ErrPasswordLength
	}
	salt := make([]byte, saltBytes)
	rand.Read(salt)
	key, err := deriveKey(ctx, password, salt)
	if err != nil {
		return "", err
	}
	return encodePHC(salt, key), nil
}

// Accept only the pinned cost and canonical, unpadded encoding. Never let a
// stored hash choose the amount of memory allocated by an HTTP request.
func parsePHC(phc string) ([]byte, []byte, bool) {
	if len(phc) != len(dummyPHC) || !strings.HasPrefix(phc, phcPrefix) {
		return nil, nil, false
	}
	s, k, _ := strings.Cut(phc[len(phcPrefix):], "$")
	encoding := base64.RawStdEncoding.Strict()
	salt, err := encoding.DecodeString(s)
	if err != nil || len(salt) != saltBytes {
		return nil, nil, false
	}
	key, err := encoding.DecodeString(k)
	return salt, key, err == nil && len(key) == keyBytes
}

func VerifyPassword(ctx context.Context, phc, password string) (bool, error) {
	salt, want, valid := parsePHC(phc)
	if !valid {
		salt, want, _ = parsePHC(dummyPHC)
	}
	if !validPasswordLength(password) {
		// Still do one bounded derivation, even for malformed credentials.
		password = ""
		valid = false
	}
	got, err := deriveKey(ctx, password, salt)
	if err != nil {
		return false, err
	}
	return subtle.ConstantTimeCompare(got, want) == 1 && valid, nil
}

type Session struct {
	User      User   `json:"user"`
	Token     string `json:"-"`
	CSRFToken string `json:"csrf_token"`
}

func randomToken() string {
	var raw [32]byte
	rand.Read(raw[:])
	return base64.RawURLEncoding.EncodeToString(raw[:])
}

func tokenHash(token string) [32]byte { return sha256.Sum256([]byte(token)) }

type AuthOptions struct {
	Notifier           RevokeNotifier
	TrustProxyLoopback bool
	InsecureDevCookie  bool
}

type Auth struct {
	db      *DB
	options AuthOptions
	now     func() time.Time
	limiter loginLimiter
}

func NewAuth(db *DB, options AuthOptions) *Auth {
	return &Auth{db: db, options: options, now: time.Now}
}

type RateLimitError struct{ RetryAfter time.Duration }

func (*RateLimitError) Error() string { return "login rate limited" }

type loginKey struct {
	ip    netip.Addr
	login [32]byte
}

type failure struct {
	login [32]byte
	at    time.Time
}

// Bound each IP's history to 20 failures and never retain a submitted login
// string (which could itself be a large or sensitive invalid input).
type loginLimiter struct {
	mu        sync.Mutex
	byIP      map[netip.Addr][]failure
	nextSweep time.Time
}

func (l *loginLimiter) prune(now time.Time) {
	if now.Before(l.nextSweep) {
		return
	}
	if l.byIP == nil {
		l.byIP = make(map[netip.Addr][]failure)
	}
	for ip, history := range l.byIP {
		if !history[len(history)-1].at.Add(failureWindow).After(now) {
			delete(l.byIP, ip)
		}
	}
	l.nextSweep = now.Add(failureWindow)
}

func waitForWindow(history []failure, key loginKey, now time.Time) time.Duration {
	var wait time.Duration
	if len(history) >= maxFailuresPerIP {
		wait = history[0].at.Add(failureWindow).Sub(now)
	}
	var first time.Time
	count := 0
	for _, f := range history {
		if f.login != key.login {
			continue
		}
		if count == 0 {
			first = f.at
		}
		count++
	}
	if count >= maxFailuresPerLogin {
		wait = max(wait, first.Add(failureWindow).Sub(now))
	}
	return wait
}

// Recheck when recording the outcome so parallel requests cannot overfill
// either window. Neither successes nor blocked requests extend a lockout.
func (l *loginLimiter) check(key loginKey, now time.Time, failed bool) time.Duration {
	l.mu.Lock()
	defer l.mu.Unlock()
	l.prune(now)
	history := slices.DeleteFunc(l.byIP[key.ip], func(f failure) bool { return !f.at.Add(failureWindow).After(now) })
	wait := waitForWindow(history, key, now)
	if failed && wait == 0 {
		history = append(history, failure{key.login, now})
	}
	if len(history) == 0 {
		delete(l.byIP, key.ip)
	} else {
		l.byIP[key.ip] = history
	}
	return wait
}

func (c credentials) rejection(match bool) AuditEvent {
	switch {
	case c.ID == 0:
		return AuditLoginUnknown
	case c.Disabled:
		return AuditLoginDisabled
	case !match:
		return AuditLoginBadPassword
	default:
		return ""
	}
}

func (a *Auth) rejectLogin(ctx context.Context, entry AuditEntry, wait time.Duration) error {
	var result error = ErrInvalidCredentials
	if wait > 0 {
		entry.Event = AuditLoginRateLimited
		result = &RateLimitError{RetryAfter: wait}
	}
	if err := a.db.AppendAudit(ctx, entry); err != nil {
		return err
	}
	return result
}

// Login runs the same KDF for unknown, disabled and active accounts. Only the
// audit event distinguishes credential failures; the client gets one error.
func (a *Auth) Login(ctx context.Context, login, password string, ip netip.Addr) (Session, error) {
	key := loginKey{ip.Unmap(), sha256.Sum256([]byte(login))}
	if wait := a.limiter.check(key, a.now(), false); wait > 0 {
		return Session{}, a.rejectLogin(ctx, AuditEntry{}, wait)
	}
	c, err := a.db.credentials(ctx, login)
	if err != nil {
		return Session{}, err
	}
	if c.ID == 0 {
		c.hash = dummyPHC
	}
	match, err := VerifyPassword(ctx, c.hash, password)
	if err != nil {
		return Session{}, err
	}
	reason := c.rejection(match)
	wait := a.limiter.check(key, a.now(), reason != "")
	if wait > 0 || reason != "" {
		return Session{}, a.rejectLogin(ctx, AuditEntry{Event: reason, ActorID: c.ID}, wait)
	}
	s := Session{User: c.User, Token: randomToken(), CSRFToken: randomToken()}
	err = a.db.startSession(ctx, c, s, a.now())
	if errors.Is(err, sql.ErrNoRows) {
		return Session{}, a.staleLogin(ctx, key, c)
	}
	if err != nil {
		return Session{}, err
	}
	return s, nil
}

func (a *Auth) staleLogin(ctx context.Context, key loginKey, old credentials) error {
	current, err := a.db.credentials(ctx, old.Login)
	if err != nil {
		return err
	}
	wait := a.limiter.check(key, a.now(), true)
	return a.rejectLogin(ctx, AuditEntry{Event: current.rejection(false), ActorID: old.ID}, wait)
}

func (a *Auth) Session(ctx context.Context, token string) (Session, error) {
	if len(token) != base64.RawURLEncoding.EncodedLen(32) {
		return Session{}, ErrUnauthenticated
	}
	return a.db.touchSession(ctx, token, a.now())
}

func (a *Auth) Logout(ctx context.Context, token string) error {
	uid, err := a.db.endSession(ctx, token)
	if err == nil {
		a.notify(uid)
	}
	return err
}

func (a *Auth) notify(uid int64) {
	if a.options.Notifier != nil {
		a.options.Notifier.RevokeUser(uid)
	}
}

func remoteIP(r *http.Request) netip.Addr {
	peer, err := netip.ParseAddrPort(r.RemoteAddr)
	if err == nil {
		return peer.Addr().Unmap().WithZone("")
	}
	ip, _ := netip.ParseAddr(r.RemoteAddr)
	return ip.Unmap().WithZone("")
}

// ClientIP trusts just the immediate loopback proxy's appended hop, including
// when there are multiple X-Forwarded-For fields. Never fall back to the left.
func ClientIP(r *http.Request, trustProxyLoopback bool) netip.Addr {
	peer := remoteIP(r)
	values := r.Header.Values("X-Forwarded-For")
	if !trustProxyLoopback || !peer.IsLoopback() || len(values) == 0 {
		return peer
	}
	last := values[len(values)-1]
	ip, err := netip.ParseAddr(strings.TrimSpace(last[strings.LastIndexByte(last, ',')+1:]))
	if err != nil || ip.Zone() != "" {
		return peer
	}
	return ip.Unmap()
}

type NewUser struct {
	Login    string `json:"login"`
	Role     Role   `json:"role"`
	Password string `json:"password"`
}

type UserPatch struct {
	Role     *Role   `json:"role,omitempty"`
	Disabled *bool   `json:"disabled,omitempty"`
	Password *string `json:"password,omitempty"`
}

// Actor zero is reserved for trusted local CLI administration. HTTP callers
// pass the authenticated owner ID, never a value decoded from the request.
func (a *Auth) CreateUser(ctx context.Context, actorID int64, input NewUser) (User, error) {
	if !loginPattern.MatchString(input.Login) || !input.Role.valid() {
		return User{}, ErrInvalidRecord
	}
	hash, err := HashPassword(ctx, input.Password)
	if err != nil {
		return User{}, err
	}
	u := User{Login: input.Login, Role: input.Role}
	err = a.db.transaction(ctx, func(tx *sql.Tx) error {
		if err := checkAdmin(ctx, tx, actorID); err != nil {
			return err
		}
		err := tx.QueryRowContext(ctx, `INSERT INTO users(login,role,password_hash) VALUES(?,?,?) RETURNING id`, u.Login, u.Role, hash).Scan(&u.ID)
		if err != nil {
			return err
		}
		return writeAudit(ctx, tx, AuditEntry{Event: AuditUserCreated, ActorID: actorID, TargetID: u.ID})
	})
	if err != nil {
		return User{}, err
	}
	return u, nil
}

func (p UserPatch) prepare(ctx context.Context) (string, error) {
	if p.Role != nil && !p.Role.valid() {
		return "", ErrInvalidRecord
	}
	if p.Password != nil {
		return HashPassword(ctx, *p.Password)
	}
	if p.Role == nil && p.Disabled == nil {
		return "", ErrInvalidRecord
	}
	return "", nil
}

type accountChange struct {
	actorID       int64
	before, after User
	hash          string
}

func (c accountChange) revokes() bool {
	return c.after.Disabled || c.before.Role != c.after.Role || c.hash != ""
}

func (c accountChange) guardOwner(ctx context.Context, tx *sql.Tx) error {
	if !c.before.enabledOwner() || c.after.enabledOwner() {
		return nil
	}
	var another bool
	err := tx.QueryRowContext(ctx, `SELECT EXISTS(SELECT 1 FROM users WHERE id<>? AND role='owner' AND disabled=0)`, c.before.ID).Scan(&another)
	if err != nil {
		return err
	}
	if !another {
		return ErrLastOwner
	}
	return nil
}

func (c accountChange) apply(ctx context.Context, tx *sql.Tx) error {
	if err := c.guardOwner(ctx, tx); err != nil {
		return err
	}
	_, err := tx.ExecContext(ctx, `UPDATE users SET role=?,disabled=?,password_hash=coalesce(nullif(?,''),password_hash),
	 auth_version=auth_version+1 WHERE id=?`, c.after.Role, c.after.Disabled, c.hash, c.after.ID)
	if err != nil {
		return err
	}
	if c.revokes() {
		if _, err := tx.ExecContext(ctx, `DELETE FROM sessions WHERE user_id=?`, c.after.ID); err != nil {
			return err
		}
	}
	return c.audit(ctx, tx)
}

func (c accountChange) audit(ctx context.Context, tx *sql.Tx) error {
	var events []AuditEvent
	if c.after.Disabled && !c.before.Disabled {
		events = append(events, AuditUserDisabled)
	}
	if c.hash != "" {
		events = append(events, AuditUserPasswordChanged)
	}
	if c.before.Role != c.after.Role || (c.before.Disabled && !c.after.Disabled) || len(events) == 0 {
		events = append(events, AuditUserUpdated)
	}
	for _, event := range events {
		if err := writeAudit(ctx, tx, AuditEntry{Event: event, ActorID: c.actorID, TargetID: c.after.ID}); err != nil {
			return err
		}
	}
	return nil
}

func (a *Auth) UpdateUser(ctx context.Context, actorID, id int64, patch UserPatch) (User, error) {
	hash, err := patch.prepare(ctx)
	if err != nil {
		return User{}, err
	}
	change := accountChange{actorID: actorID, hash: hash}
	err = a.db.transaction(ctx, func(tx *sql.Tx) error {
		if err := checkAdmin(ctx, tx, actorID); err != nil {
			return err
		}
		before, err := userByID(ctx, tx, id)
		if err != nil {
			return err
		}
		change.before, change.after = before, before
		if patch.Role != nil {
			change.after.Role = *patch.Role
		}
		if patch.Disabled != nil {
			change.after.Disabled = *patch.Disabled
		}
		return change.apply(ctx, tx)
	})
	if err != nil {
		return User{}, err
	}
	if change.revokes() {
		a.notify(id)
	}
	return change.after, nil
}

type AppearancePreferences struct {
	Preset        string        `json:"preset"`
	SurfaceTone   int           `json:"surface_tone"`
	Accent        string        `json:"accent"`
	Contrast      string        `json:"contrast"`
	ActiveThemeID string        `json:"active_theme_id,omitempty"`
	CustomThemes  []CustomTheme `json:"custom_themes"`
}

type CustomTheme struct {
	ID          string `json:"id"`
	Name        string `json:"name"`
	Base        string `json:"base"`
	SurfaceTone int    `json:"surface_tone"`
	Accent      string `json:"accent"`
	Contrast    string `json:"contrast"`
}

var (
	themeID    = regexp.MustCompile(`^[a-zA-Z0-9][a-zA-Z0-9_-]{0,63}$`)
	themeName  = regexp.MustCompile(`^[^\p{Cc}\p{Cf}]{1,64}$`)
	themeColor = regexp.MustCompile(`^#[a-fA-F0-9]{6}$`)
)

func validAppearance(base string, tone int, accent, contrast string) bool {
	curated := []string{"neutral", "stone", "ochre", "slate", "terracotta", "sage"}
	return (base == "dark" || base == "light") && tone >= -2 && tone <= 2 &&
		(slices.Contains(curated, accent) || themeColor.MatchString(accent)) &&
		slices.Contains([]string{"standard", "crisp", "high"}, contrast)
}

func (t CustomTheme) valid() bool {
	return themeID.MatchString(t.ID) && themeName.MatchString(t.Name) && strings.TrimSpace(t.Name) != "" &&
		validAppearance(t.Base, t.SurfaceTone, t.Accent, t.Contrast)
}

func (p AppearancePreferences) Validate() error {
	if !validAppearance(p.Preset, p.SurfaceTone, p.Accent, p.Contrast) || len(p.CustomThemes) > 12 {
		return ErrInvalidPreferences
	}
	seen := make(map[string]bool)
	for _, theme := range p.CustomThemes {
		if !theme.valid() || seen[theme.ID] {
			return ErrInvalidPreferences
		}
		seen[theme.ID] = true
	}
	if p.ActiveThemeID != "" && !seen[p.ActiveThemeID] {
		return ErrInvalidPreferences
	}
	return nil
}

// Normalize existing SQLite rows and requests from older desktop clients at
// the same boundary. Do not admit retired accent names in the new schema.
func (p *AppearancePreferences) normalizeLegacy() {
	switch p.Preset {
	case "orca-obsidian", "graphite", "high-contrast":
		p.Preset = "dark"
	case "warm-paper":
		p.Preset = "light"
	default:
		return
	}
	switch p.Accent {
	case "emerald":
		p.Accent = "neutral"
	case "amber":
		p.Accent = "ochre"
	}
}

// Distinguish a valid zero tone from omitted/null values, also inside saved themes.
func decodeTheme(data []byte, value any, tone *int) error {
	*tone = -3 // JSON null leaves a non-pointer integer unchanged.
	d := json.NewDecoder(bytes.NewReader(data))
	d.DisallowUnknownFields()
	if err := d.Decode(value); err != nil {
		return ErrInvalidPreferences
	}
	return nil
}

func (t *CustomTheme) UnmarshalJSON(data []byte) error {
	type wire CustomTheme
	var next CustomTheme
	if err := decodeTheme(data, (*wire)(&next), &next.SurfaceTone); err != nil || !next.valid() {
		return ErrInvalidPreferences
	}
	*t = next
	return nil
}

func (p *AppearancePreferences) UnmarshalJSON(data []byte) error {
	type wire AppearancePreferences
	var next AppearancePreferences
	if err := decodeTheme(data, (*wire)(&next), &next.SurfaceTone); err != nil {
		return err
	}
	next.normalizeLegacy()
	if err := next.Validate(); err != nil {
		return err
	}
	if next.CustomThemes == nil {
		next.CustomThemes = []CustomTheme{}
	}
	*p = next
	return nil
}
