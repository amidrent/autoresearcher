// Package studio stores Research Studio accounts and collaboration data separately
// from the immutable scientific evidence in runs/.
package studio

import (
	"context"
	"database/sql"
	"encoding/json"
	"errors"
	"fmt"
	"net/url"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"syscall"
	"time"

	"modernc.org/sqlite"
	sqlite3 "modernc.org/sqlite/lib"
)

const schema = `
CREATE TABLE IF NOT EXISTS users (
 id INTEGER PRIMARY KEY, login TEXT NOT NULL UNIQUE, password_hash TEXT NOT NULL,
 role TEXT NOT NULL CHECK(role IN ('owner','advisor')),
 disabled INTEGER NOT NULL DEFAULT 0 CHECK(disabled IN (0,1)),
 auth_version INTEGER NOT NULL DEFAULT 1,
 preferences TEXT NOT NULL DEFAULT '{"preset":"dark","surface_tone":0,"accent":"neutral","contrast":"standard","custom_themes":[]}' CHECK(json_valid(preferences))
) STRICT;
CREATE TABLE IF NOT EXISTS sessions (
 token_hash BLOB PRIMARY KEY CHECK(length(token_hash)=32), user_id INTEGER NOT NULL REFERENCES users(id),
 csrf_token TEXT NOT NULL, created_at INTEGER NOT NULL, last_seen INTEGER NOT NULL
) STRICT;
CREATE INDEX IF NOT EXISTS sessions_user ON sessions(user_id);
CREATE TABLE IF NOT EXISTS annotations (
 id INTEGER PRIMARY KEY, run_id TEXT NOT NULL, actor_id INTEGER NOT NULL REFERENCES users(id),
 anchor TEXT NOT NULL CHECK(length(anchor)>0), revision_sha256 TEXT NOT NULL CHECK(length(revision_sha256)=64),
 body TEXT NOT NULL CHECK(length(body)>0), created_at INTEGER NOT NULL DEFAULT (unixepoch())
) STRICT;
CREATE INDEX IF NOT EXISTS annotations_run ON annotations(run_id,id);
CREATE TABLE IF NOT EXISTS proposals (
 id INTEGER PRIMARY KEY, actor_id INTEGER NOT NULL REFERENCES users(id),
 title TEXT NOT NULL CHECK(length(title)>0), body TEXT NOT NULL CHECK(length(body)>0),
 promoted INTEGER NOT NULL DEFAULT 0 CHECK(promoted IN (0,1)), created_at INTEGER NOT NULL DEFAULT (unixepoch())
) STRICT;
CREATE TABLE IF NOT EXISTS verdicts (
 id INTEGER PRIMARY KEY, run_id TEXT NOT NULL, actor_id INTEGER NOT NULL REFERENCES users(id),
 stage INTEGER NOT NULL CHECK(stage IN (6,7)), fingerprint TEXT NOT NULL CHECK(length(fingerprint)=64),
 decision TEXT NOT NULL CHECK(decision IN ('approve','needs_revision','reject')),
 body TEXT NOT NULL, created_at INTEGER NOT NULL DEFAULT (unixepoch())
) STRICT;
CREATE INDEX IF NOT EXISTS verdicts_run ON verdicts(run_id,id);
CREATE TABLE IF NOT EXISTS budget_overrides (
 run_id TEXT PRIMARY KEY, max_waves INTEGER NOT NULL CHECK(max_waves>=1),
 max_wall_minutes INTEGER NOT NULL CHECK(max_wall_minutes>=1), actor_id INTEGER NOT NULL REFERENCES users(id)
) STRICT;
CREATE TABLE IF NOT EXISTS run_lineage (
 run_id TEXT PRIMARY KEY, parent_run_id TEXT NOT NULL CHECK(run_id<>parent_run_id),
 actor_id INTEGER NOT NULL REFERENCES users(id), created_at INTEGER NOT NULL DEFAULT (unixepoch())
) STRICT;
CREATE TABLE IF NOT EXISTS audit_log (
 id INTEGER PRIMARY KEY, event TEXT NOT NULL, actor_id INTEGER REFERENCES users(id),
 target_id INTEGER NOT NULL, run_id TEXT NOT NULL, hint_id TEXT NOT NULL,
 created_at INTEGER NOT NULL DEFAULT (unixepoch())
) STRICT;
CREATE UNIQUE INDEX IF NOT EXISTS audit_hint ON audit_log(hint_id) WHERE hint_id<>'';
CREATE TRIGGER IF NOT EXISTS audit_no_update BEFORE UPDATE ON audit_log
 BEGIN SELECT RAISE(ABORT,'append-only audit log'); END;
CREATE TRIGGER IF NOT EXISTS audit_no_delete BEFORE DELETE ON audit_log
 BEGIN SELECT RAISE(ABORT,'append-only audit log'); END;
`

var (
	errUnsafeDB      = errors.New("studio database requires a private 0700 directory and regular 0600 file")
	ErrInvalidRecord = errors.New("invalid studio record")
	ErrInvalidBudget = errors.New("budget outside intake cap")
	runIDPattern     = regexp.MustCompile(`^[a-zA-Z0-9][a-zA-Z0-9._-]{1,95}$`)
	shaPattern       = regexp.MustCompile(`^[a-f0-9]{64}$`)
)

type DB struct{ sql *sql.DB }

// OpenDB applies connection-local pragmas on every connection. IMMEDIATE makes
// read/check/write transactions (notably the last-owner check) serialize across
// separate CLI and server processes, not just goroutines sharing one handle.
func OpenDB(path string) (*DB, error) {
	abs, err := prepareDB(path)
	if err != nil {
		return nil, err
	}
	dsn := url.URL{Scheme: "file", Path: abs, RawQuery: "mode=rw&_pragma=busy_timeout(5000)&_pragma=foreign_keys(ON)&_pragma=recursive_triggers(ON)&_txlock=immediate"}
	pool, err := sql.Open("sqlite", dsn.String())
	if err != nil {
		return nil, err
	}
	pool.SetMaxOpenConns(8)
	db := &DB{sql: pool}
	if err := db.initialize(); err != nil {
		pool.Close()
		return nil, fmt.Errorf("initialize studio: %w", err)
	}
	return db, nil
}

func (db *DB) Close() error { return db.sql.Close() }

// Walk before creating anything below an existing component. MkdirAll alone
// would follow an ancestor symlink and create directories in its target.
func privateDir(dir string) error {
	path := string(os.PathSeparator)
	for _, part := range strings.Split(dir, string(os.PathSeparator)) {
		path = filepath.Join(path, part)
		info, err := os.Lstat(path)
		if os.IsNotExist(err) {
			if err := os.Mkdir(path, 0700); err != nil && !os.IsExist(err) {
				return err
			}
			info, err = os.Lstat(path)
		}
		if err != nil || !info.IsDir() {
			return errUnsafeDB
		}
		if path == dir && !privateMode(info, os.ModeDir|0700) {
			return errUnsafeDB
		}
	}
	return nil
}

func privateMode(info os.FileInfo, mode os.FileMode) bool {
	st, ok := info.Sys().(*syscall.Stat_t)
	return ok && int(st.Uid) == os.Geteuid() && info.Mode() == mode && (info.IsDir() || st.Nlink == 1)
}

func prepareDB(path string) (string, error) {
	if strings.TrimSpace(path) == "" || path == ":memory:" || strings.HasSuffix(path, "/") || strings.HasPrefix(path, "file:") {
		return "", errUnsafeDB
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return "", err
	}
	if err := privateDir(filepath.Dir(abs)); err != nil {
		return "", err
	}
	for _, suffix := range []string{"-journal", "-wal", "-shm", ""} {
		if err := checkDBFile(abs+suffix, suffix == ""); err != nil {
			return "", err
		}
	}
	return abs, nil
}

func checkDBFile(path string, create bool) error {
	if create {
		// Don't open and close an existing SQLite file outside the driver:
		// close(2) could discard another connection's process-wide locks.
		f, err := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY|syscall.O_NOFOLLOW, 0600)
		if err == nil {
			if err := f.Close(); err != nil {
				return err
			}
		} else if !os.IsExist(err) {
			return err
		}
	}
	info, err := os.Lstat(path)
	if os.IsNotExist(err) && !create {
		return nil
	}
	if err != nil || !privateMode(info, 0600) {
		return errUnsafeDB
	}
	return nil
}

func (db *DB) initialize() error {
	// Concurrent first opens can lose the WAL lock upgrade even with a busy timeout.
	deadline := time.Now().Add(5 * time.Second)
	for {
		var mode string
		err := db.sql.QueryRow("PRAGMA journal_mode=WAL").Scan(&mode)
		var busy *sqlite.Error
		if errors.As(err, &busy) && busy.Code()&255 == sqlite3.SQLITE_BUSY && time.Now().Before(deadline) {
			time.Sleep(10 * time.Millisecond)
			continue
		}
		if err != nil {
			return err
		}
		if mode != "wal" {
			return errors.New("SQLite WAL unavailable")
		}
		break
	}
	return db.transaction(context.Background(), func(tx *sql.Tx) error {
		_, err := tx.Exec(schema)
		return err
	})
}

func (db *DB) transaction(ctx context.Context, work func(*sql.Tx) error) error {
	tx, err := db.sql.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer tx.Rollback()
	if err := work(tx); err != nil {
		return err
	}
	return tx.Commit()
}

func collect[T any](rows *sql.Rows, err error, scan func(*sql.Rows, *T) error) ([]T, error) {
	if err != nil {
		return nil, err
	}
	defer rows.Close()
	items := []T{}
	for rows.Next() {
		var item T
		if err := scan(rows, &item); err != nil {
			return nil, err
		}
		items = append(items, item)
	}
	return items, rows.Err()
}

type User struct {
	ID       int64  `json:"id"`
	Login    string `json:"login"`
	Role     Role   `json:"role"`
	Disabled bool   `json:"disabled"`
}

func (db *DB) Users(ctx context.Context) ([]User, error) {
	rows, err := db.sql.QueryContext(ctx, "SELECT id,login,role,disabled FROM users ORDER BY id")
	return collect(rows, err, func(r *sql.Rows, u *User) error {
		return r.Scan(&u.ID, &u.Login, &u.Role, &u.Disabled)
	})
}

func (db *DB) UserByLogin(ctx context.Context, login string) (User, error) {
	var u User
	err := db.sql.QueryRowContext(ctx, "SELECT id,login,role,disabled FROM users WHERE login=?", login).
		Scan(&u.ID, &u.Login, &u.Role, &u.Disabled)
	return u, err
}

func userByID(ctx context.Context, tx *sql.Tx, id int64) (User, error) {
	var u User
	err := tx.QueryRowContext(ctx, "SELECT id,login,role,disabled FROM users WHERE id=?", id).
		Scan(&u.ID, &u.Login, &u.Role, &u.Disabled)
	return u, err
}

type credentials struct {
	User
	hash    string
	version int64
}

func (db *DB) credentials(ctx context.Context, login string) (credentials, error) {
	var c credentials
	err := db.sql.QueryRowContext(ctx, `SELECT id,login,role,disabled,password_hash,auth_version FROM users WHERE login=?`, login).
		Scan(&c.ID, &c.Login, &c.Role, &c.Disabled, &c.hash, &c.version)
	if errors.Is(err, sql.ErrNoRows) {
		return credentials{}, nil
	}
	return c, err
}

// A successful password check does not authorize a stale login: the account
// might have changed during Argon2. Check its version under the write lock.
func (db *DB) startSession(ctx context.Context, c credentials, session Session, now time.Time) error {
	digest := tokenHash(session.Token)
	return db.transaction(ctx, func(tx *sql.Tx) error {
		_, err := tx.ExecContext(ctx, `DELETE FROM sessions WHERE last_seen<=? OR created_at<=?`,
			now.Add(-idleTTL).UnixMilli(), now.Add(-absoluteTTL).UnixMilli())
		if err != nil {
			return err
		}
		var id int64
		err = tx.QueryRowContext(ctx, `INSERT INTO sessions(token_hash,user_id,csrf_token,created_at,last_seen)
		 SELECT ?,id,?,?,? FROM users WHERE id=? AND auth_version=? AND disabled=0 RETURNING user_id`,
			digest[:], session.CSRFToken, now.UnixMilli(), now.UnixMilli(), c.ID, c.version).Scan(&id)
		if err != nil {
			return err
		}
		return writeAudit(ctx, tx, AuditEntry{Event: AuditLoginOK, ActorID: id})
	})
}

func (db *DB) touchSession(ctx context.Context, token string, now time.Time) (Session, error) {
	digest := tokenHash(token)
	s := Session{Token: token}
	err := db.transaction(ctx, func(tx *sql.Tx) error {
		var id int64
		err := tx.QueryRowContext(ctx, `UPDATE sessions SET last_seen=max(last_seen,?)
		 WHERE token_hash=? AND last_seen>? AND created_at>? RETURNING user_id,csrf_token`,
			now.UnixMilli(), digest[:], now.Add(-idleTTL).UnixMilli(), now.Add(-absoluteTTL).UnixMilli()).Scan(&id, &s.CSRFToken)
		if err != nil {
			return err
		}
		s.User, err = userByID(ctx, tx, id)
		if s.User.Disabled {
			return ErrUnauthenticated
		}
		return err
	})
	if errors.Is(err, sql.ErrNoRows) {
		return Session{}, ErrUnauthenticated
	}
	if err != nil {
		return Session{}, err
	}
	return s, nil
}

func (db *DB) endSession(ctx context.Context, token string) (int64, error) {
	digest := tokenHash(token)
	var id int64
	err := db.transaction(ctx, func(tx *sql.Tx) error {
		err := tx.QueryRowContext(ctx, `DELETE FROM sessions WHERE token_hash=? RETURNING user_id`, digest[:]).Scan(&id)
		if err != nil {
			return err
		}
		return writeAudit(ctx, tx, AuditEntry{Event: AuditLogout, ActorID: id})
	})
	if errors.Is(err, sql.ErrNoRows) {
		return 0, ErrUnauthenticated
	}
	return id, err
}

func (db *DB) Preferences(ctx context.Context, uid int64) (AppearancePreferences, error) {
	var raw string
	var p AppearancePreferences
	err := db.sql.QueryRowContext(ctx, "SELECT preferences FROM users WHERE id=?", uid).Scan(&raw)
	if err != nil {
		return p, err
	}
	err = json.Unmarshal([]byte(raw), &p)
	return p, err
}

func (db *DB) SetPreferences(ctx context.Context, uid int64, p AppearancePreferences) error {
	if err := p.Validate(); err != nil {
		return err
	}
	data, err := json.Marshal(p)
	if err != nil {
		return err
	}
	_, err = db.mutate(ctx, AuditEntry{Event: AuditPrefsUpdated, ActorID: uid},
		`UPDATE users SET preferences=? WHERE id=? RETURNING id`, string(data), uid)
	return err
}

// Each mutation and its audit row commit together. Re-check privileges inside
// the transaction so a revoked actor cannot use an in-flight HTTP request.
func (db *DB) mutate(ctx context.Context, entry AuditEntry, query string, args ...any) (int64, error) {
	err := db.transaction(ctx, func(tx *sql.Tx) error {
		ownerOnly := entry.Event == AuditProposalPromoted || entry.Event == AuditBudgetUpdated || entry.Event == AuditChildRunScaffolded
		if err := checkActor(ctx, tx, entry.ActorID, ownerOnly); err != nil {
			return err
		}
		if err := tx.QueryRowContext(ctx, query, args...).Scan(&entry.TargetID); err != nil {
			return err
		}
		return writeAudit(ctx, tx, entry)
	})
	if err != nil {
		return 0, err
	}
	return entry.TargetID, nil
}

type Annotation struct {
	ID             int64  `json:"id"`
	RunID          string `json:"run_id"`
	ActorID        int64  `json:"actor_id"`
	Anchor         string `json:"anchor"`
	RevisionSHA256 string `json:"revision_sha256"`
	Body           string `json:"body"`
	CreatedAt      int64  `json:"created_at"`
}

func (db *DB) AddAnnotation(ctx context.Context, actorID int64, a Annotation) (int64, error) {
	if !runIDPattern.MatchString(a.RunID) || !shaPattern.MatchString(a.RevisionSHA256) || strings.TrimSpace(a.Body) == "" || strings.TrimSpace(a.Anchor) == "" {
		return 0, ErrInvalidRecord
	}
	return db.mutate(ctx, AuditEntry{Event: AuditAnnotationAdded, ActorID: actorID, RunID: a.RunID},
		`INSERT INTO annotations(run_id,actor_id,anchor,revision_sha256,body) VALUES(?,?,?,?,?) RETURNING id`,
		a.RunID, actorID, a.Anchor, a.RevisionSHA256, a.Body)
}

func (db *DB) Annotations(ctx context.Context, runID string) ([]Annotation, error) {
	rows, err := db.sql.QueryContext(ctx, `SELECT id,run_id,actor_id,anchor,revision_sha256,body,created_at FROM annotations WHERE run_id=? ORDER BY id`, runID)
	return collect(rows, err, func(r *sql.Rows, a *Annotation) error {
		return r.Scan(&a.ID, &a.RunID, &a.ActorID, &a.Anchor, &a.RevisionSHA256, &a.Body, &a.CreatedAt)
	})
}

type Proposal struct {
	ID        int64  `json:"id"`
	ActorID   int64  `json:"actor_id"`
	Title     string `json:"title"`
	Body      string `json:"body"`
	Promoted  bool   `json:"promoted"`
	CreatedAt int64  `json:"created_at"`
}

func (db *DB) AddProposal(ctx context.Context, actorID int64, p Proposal) (int64, error) {
	if strings.TrimSpace(p.Title) == "" || strings.TrimSpace(p.Body) == "" {
		return 0, ErrInvalidRecord
	}
	return db.mutate(ctx, AuditEntry{Event: AuditProposalAdded, ActorID: actorID},
		`INSERT INTO proposals(actor_id,title,body) VALUES(?,?,?) RETURNING id`, actorID, p.Title, p.Body)
}

func (db *DB) PromoteProposal(ctx context.Context, actorID, id int64) error {
	_, err := db.mutate(ctx, AuditEntry{Event: AuditProposalPromoted, ActorID: actorID},
		`UPDATE proposals SET promoted=1 WHERE id=? AND promoted=0 RETURNING id`, id)
	return err
}

func (db *DB) Proposals(ctx context.Context) ([]Proposal, error) {
	rows, err := db.sql.QueryContext(ctx, `SELECT id,actor_id,title,body,promoted,created_at FROM proposals ORDER BY id`)
	return collect(rows, err, func(r *sql.Rows, p *Proposal) error {
		return r.Scan(&p.ID, &p.ActorID, &p.Title, &p.Body, &p.Promoted, &p.CreatedAt)
	})
}

type Verdict struct {
	ID          int64  `json:"id"`
	RunID       string `json:"run_id"`
	ActorID     int64  `json:"actor_id"`
	Stage       int    `json:"stage"`
	Fingerprint string `json:"fingerprint"`
	Decision    string `json:"decision"`
	Body        string `json:"body"`
	CreatedAt   int64  `json:"created_at"`
	Superseded  bool   `json:"superseded"`
}

// The scanner supplies the verified stage fingerprint, never a publication flag.
func (db *DB) RecordVerdict(ctx context.Context, actorID int64, v Verdict) (int64, error) {
	if !runIDPattern.MatchString(v.RunID) || !shaPattern.MatchString(v.Fingerprint) || (v.Stage != 6 && v.Stage != 7) {
		return 0, ErrInvalidRecord
	}
	if v.Decision != "approve" && v.Decision != "needs_revision" && v.Decision != "reject" {
		return 0, ErrInvalidRecord
	}
	return db.mutate(ctx, AuditEntry{Event: AuditVerdictRecorded, ActorID: actorID, RunID: v.RunID},
		`INSERT INTO verdicts(run_id,actor_id,stage,fingerprint,decision,body) VALUES(?,?,?,?,?,?) RETURNING id`,
		v.RunID, actorID, v.Stage, v.Fingerprint, v.Decision, v.Body)
}

func (db *DB) Verdicts(ctx context.Context, runID string, current map[int]string) ([]Verdict, error) {
	rows, err := db.sql.QueryContext(ctx, `SELECT id,run_id,actor_id,stage,fingerprint,decision,body,created_at FROM verdicts WHERE run_id=? ORDER BY id`, runID)
	return collect(rows, err, func(r *sql.Rows, v *Verdict) error {
		err := r.Scan(&v.ID, &v.RunID, &v.ActorID, &v.Stage, &v.Fingerprint, &v.Decision, &v.Body, &v.CreatedAt)
		v.Superseded = current[v.Stage] != v.Fingerprint
		return err
	})
}

type Budget struct {
	MaxWaves       int `json:"max_waves"`
	MaxWallMinutes int `json:"max_wall_minutes"`
}

type BudgetOverride struct {
	RunID string `json:"run_id"`
	Budget
}

func (db *DB) SetBudget(ctx context.Context, actorID int64, b BudgetOverride, cap Budget) error {
	if !runIDPattern.MatchString(b.RunID) {
		return ErrInvalidRecord
	}
	if b.MaxWaves < 1 || b.MaxWaves > cap.MaxWaves || b.MaxWallMinutes < 1 || b.MaxWallMinutes > cap.MaxWallMinutes {
		return ErrInvalidBudget
	}
	_, err := db.mutate(ctx, AuditEntry{Event: AuditBudgetUpdated, ActorID: actorID, RunID: b.RunID},
		`INSERT INTO budget_overrides(run_id,max_waves,max_wall_minutes,actor_id) VALUES(?,?,?,?)
		 ON CONFLICT(run_id) DO UPDATE SET max_waves=excluded.max_waves,max_wall_minutes=excluded.max_wall_minutes,actor_id=excluded.actor_id RETURNING 0`,
		b.RunID, b.MaxWaves, b.MaxWallMinutes, actorID)
	return err
}

func (db *DB) Budget(ctx context.Context, runID string) (Budget, error) {
	var b Budget
	err := db.sql.QueryRowContext(ctx, `SELECT max_waves,max_wall_minutes FROM budget_overrides WHERE run_id=?`, runID).Scan(&b.MaxWaves, &b.MaxWallMinutes)
	return b, err
}

func (db *DB) RecordLineage(ctx context.Context, actorID int64, child, parent string) error {
	if !runIDPattern.MatchString(child) || !runIDPattern.MatchString(parent) || child == parent {
		return ErrInvalidRecord
	}
	_, err := db.mutate(ctx, AuditEntry{Event: AuditChildRunScaffolded, ActorID: actorID, RunID: child},
		`INSERT INTO run_lineage(run_id,parent_run_id,actor_id) VALUES(?,?,?) RETURNING 0`, child, parent, actorID)
	return err
}

func (db *DB) ParentRun(ctx context.Context, child string) (string, error) {
	var parent string
	err := db.sql.QueryRowContext(ctx, `SELECT parent_run_id FROM run_lineage WHERE run_id=?`, child).Scan(&parent)
	return parent, err
}
