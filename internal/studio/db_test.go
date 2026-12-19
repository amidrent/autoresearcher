package studio

import (
	"database/sql"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"syscall"
	"testing"
)

func mustOK(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func wantErr(t *testing.T, got, want error) {
	t.Helper()
	if !errors.Is(got, want) {
		t.Fatalf("error: got %v, want %v", got, want)
	}
}

func equal[T comparable](t *testing.T, got, want T) {
	t.Helper()
	if got != want {
		t.Fatalf("got %v, want %v", got, want)
	}
}

func studioDBPath(t *testing.T) string {
	t.Helper()
	return filepath.Join(t.TempDir(), "state", "studio.sqlite")
}

func openTestDB(t *testing.T, path string) *DB {
	t.Helper()
	db, err := OpenDB(path)
	mustOK(t, err)
	t.Cleanup(func() { mustOK(t, db.Close()) })
	return db
}

func testAuth(t *testing.T) *Auth {
	t.Helper()
	return NewAuth(openTestDB(t, studioDBPath(t)), AuthOptions{})
}

func auditItems(t *testing.T, db *DB) []AuditEntry {
	t.Helper()
	items, err := db.AuditLog(t.Context(), 0, 1000)
	mustOK(t, err)
	return items
}

func wantEvents(t *testing.T, db *DB, want ...AuditEvent) {
	t.Helper()
	var got []AuditEvent
	for _, entry := range auditItems(t, db) {
		got = append(got, entry.Event)
	}
	if !slices.Equal(got, want) {
		t.Fatalf("audit: got %v, want %v", got, want)
	}
}

func TestDBPrivateWALOnEveryConnection(t *testing.T) {
	path := studioDBPath(t) + "?mode=memory&x=#fragment"
	db := openTestDB(t, path)
	for name, mode := range map[string]os.FileMode{filepath.Dir(path): os.ModeDir | 0700, path: 0600, path + "-wal": 0600, path + "-shm": 0600} {
		info, err := os.Lstat(name)
		mustOK(t, err)
		equal(t, info.Mode(), mode)
	}
	for range 3 {
		conn, err := db.sql.Conn(t.Context())
		mustOK(t, err)
		defer conn.Close()
		for pragma, want := range map[string]string{"journal_mode": "wal", "foreign_keys": "1", "busy_timeout": "5000"} {
			var got string
			mustOK(t, conn.QueryRowContext(t.Context(), "PRAGMA "+pragma).Scan(&got))
			equal(t, got, want)
		}
	}
	if err := db.AppendAudit(t.Context(), AuditEntry{Event: AuditLogout, ActorID: 99}); err == nil {
		t.Fatal("foreign key accepted nonexistent actor")
	}
}

func rejectDB(t *testing.T, path string) {
	t.Helper()
	db, err := OpenDB(path)
	if err == nil {
		db.Close()
		t.Fatalf("unsafe path accepted: %q", path)
	}
}

func TestDBRejectsSymlinksBeforeCreation(t *testing.T) {
	base := t.TempDir()
	realDir := filepath.Join(base, "real")
	mustOK(t, os.Mkdir(realDir, 0700))
	alias := filepath.Join(base, "alias")
	mustOK(t, os.Symlink(realDir, alias))
	rejectDB(t, filepath.Join(alias, "db"))
	rejectDB(t, filepath.Join(alias, "nested", "db"))
	entries, err := os.ReadDir(realDir)
	mustOK(t, err)
	equal(t, len(entries), 0)
	target := filepath.Join(realDir, "target")
	mustOK(t, os.WriteFile(target, []byte("untouched"), 0600))
	for i, suffix := range []string{"", "-wal", "-shm", "-journal"} {
		path := filepath.Join(realDir, fmt.Sprintf("db%d", i))
		mustOK(t, os.Symlink(target, path+suffix))
		rejectDB(t, path)
	}
	data, err := os.ReadFile(target)
	mustOK(t, err)
	equal(t, string(data), "untouched")
}

func TestDBRejectsPermissiveModesAndSpecialFiles(t *testing.T) {
	for _, path := range []string{"", ":memory:", "file:confused?mode=memory", t.TempDir() + "/"} {
		rejectDB(t, path)
	}
	path := studioDBPath(t)
	dir := filepath.Dir(path)
	mustOK(t, os.Mkdir(dir, 0700))
	mustOK(t, os.Chmod(dir, 0755))
	rejectDB(t, path)
	mustOK(t, os.Chmod(dir, 0700))
	mustOK(t, os.WriteFile(path, nil, 0600))
	mustOK(t, os.Chmod(path, 0644))
	rejectDB(t, path)
	mustOK(t, os.Chmod(path, 0600))
	mustOK(t, os.Link(path, path+".alias"))
	rejectDB(t, path)
	mustOK(t, syscall.Mkfifo(path+".pipe", 0600))
	rejectDB(t, path+".pipe")
	mustOK(t, os.WriteFile(path+".corrupt", []byte("not SQLite"), 0600))
	rejectDB(t, path+".corrupt")
}

func TestDBConcurrentWALWritesAcrossHandles(t *testing.T) {
	path := studioDBPath(t)
	stores := []*DB{openTestDB(t, path), openTestDB(t, path)}
	ctx := t.Context()
	const n = 64
	var wg sync.WaitGroup
	start := make(chan struct{})
	for i := range n {
		wg.Go(func() {
			<-start
			err := stores[i%2].AppendAudit(ctx, AuditEntry{Event: AuditStageStarted, RunID: fmt.Sprintf("run-%d", i)})
			if err != nil {
				t.Error(err)
			}
		})
	}
	close(start)
	wg.Wait()
	items := auditItems(t, stores[0])
	equal(t, len(items), n)
	seen := map[string]bool{}
	for i, e := range items {
		equal(t, e.ID, int64(i+1))
		seen[e.RunID] = true
	}
	equal(t, len(seen), n)
	page, err := stores[1].AuditLog(ctx, items[9].ID, 3)
	mustOK(t, err)
	if !slices.Equal(page, items[10:13]) {
		t.Fatal("audit cursor lost committed events")
	}
}

func TestAuditAppendOnlyAndHintReconciliation(t *testing.T) {
	db := openTestDB(t, studioDBPath(t))
	ctx := t.Context()
	e := AuditEntry{Event: AuditHintReconciled, RunID: "run-1", HintID: "h_" + strings.Repeat("a", 24)}
	mustOK(t, db.AppendAudit(ctx, e))
	e.Event = AuditHintQueued
	mustOK(t, db.AppendAudit(ctx, e))
	for _, query := range []string{`UPDATE audit_log SET target_id=7`, `DELETE FROM audit_log`,
		`INSERT OR REPLACE INTO audit_log SELECT * FROM audit_log`} {
		if _, err := db.sql.Exec(query); err == nil {
			t.Fatalf("audit mutation accepted: %s", query)
		}
	}
	for _, bad := range []AuditEntry{{Event: "unknown"}, {Event: AuditLoginOK, RunID: "../path"},
		{Event: AuditLogout, HintID: "untrusted"}, {Event: AuditHintQueued, RunID: "run-1", HintID: "bad"}} {
		wantErr(t, db.AppendAudit(ctx, bad), ErrInvalidRecord)
	}
	_, err := db.AuditLog(ctx, 0, 1001)
	wantErr(t, err, ErrInvalidRecord)
	wantEvents(t, db, AuditHintReconciled)
}

func TestDBCollaborationPersistsWithoutSpoofingActors(t *testing.T) {
	path := studioDBPath(t)
	db := openTestDB(t, path)
	a := NewAuth(db, AuthOptions{})
	owner := createTestUser(t, a, "owner", RoleOwner)
	advisor := createTestUser(t, a, "reader", RoleAdvisor)
	ctx := t.Context()
	note := Annotation{RunID: "run-1", ActorID: owner.ID, Anchor: "Solution.main", RevisionSHA256: strings.Repeat("b", 64), Body: "  ∀ x, x = x\n"}
	id, err := db.AddAnnotation(ctx, advisor.ID, note)
	mustOK(t, err)
	proposal := Proposal{Title: "A problem", Body: "Consider λx. x", Promoted: true, ActorID: owner.ID}
	pid, err := db.AddProposal(ctx, advisor.ID, proposal)
	mustOK(t, err)
	wantErr(t, db.PromoteProposal(ctx, advisor.ID, pid), ErrForbidden)
	proposals, err := db.Proposals(ctx)
	mustOK(t, err)
	equal(t, proposals[0].Promoted, false)
	mustOK(t, db.PromoteProposal(ctx, owner.ID, pid))
	wantErr(t, db.PromoteProposal(ctx, owner.ID, pid), sql.ErrNoRows)
	mustOK(t, db.Close())
	reopened := openTestDB(t, path)
	items, err := reopened.Annotations(ctx, note.RunID)
	mustOK(t, err)
	equal(t, len(items), 1)
	note.ID, note.ActorID, note.CreatedAt = id, advisor.ID, items[0].CreatedAt
	equal(t, items[0], note)
	proposals, err = reopened.Proposals(ctx)
	mustOK(t, err)
	equal(t, len(proposals), 1)
	proposal.ID, proposal.ActorID, proposal.CreatedAt = pid, advisor.ID, proposals[0].CreatedAt
	equal(t, proposals[0], proposal)
	wantEvents(t, reopened, AuditUserCreated, AuditUserCreated, AuditAnnotationAdded, AuditProposalAdded, AuditProposalPromoted)
}

func TestDBVerdictsBoundToStages(t *testing.T) {
	a := testAuth(t)
	uid := createTestUser(t, a, "reader", RoleAdvisor).ID
	ctx := t.Context()
	current := map[int]string{6: strings.Repeat("a", 64), 7: strings.Repeat("b", 64)}
	for _, stage := range []int{6, 7} {
		v := Verdict{RunID: "run-1", Stage: stage, Fingerprint: current[stage], Decision: "needs_revision", Body: "Check bound"}
		_, err := a.db.RecordVerdict(ctx, uid, v)
		mustOK(t, err)
	}
	current[7] = strings.Repeat("c", 64)
	items, err := a.db.Verdicts(ctx, "run-1", current)
	mustOK(t, err)
	equal(t, len(items), 2)
	equal(t, items[0].Superseded, false)
	equal(t, items[1].Superseded, true)
	equal(t, items[1].Fingerprint, strings.Repeat("b", 64))
	for _, v := range []Verdict{
		{RunID: "run-1", Stage: 5, Fingerprint: current[6], Decision: "approve"},
		{RunID: "run-1", Stage: 6, Fingerprint: current[6], Decision: "attested"},
		{RunID: "run-1", Stage: 7, Fingerprint: "stale", Decision: "reject"},
	} {
		_, err := a.db.RecordVerdict(ctx, uid, v)
		wantErr(t, err, ErrInvalidRecord)
	}
	wantEvents(t, a.db, AuditUserCreated, AuditVerdictRecorded, AuditVerdictRecorded)
}

func TestDBOwnerOnlyBudgetAndImmutableLineage(t *testing.T) {
	a := testAuth(t)
	owner := createTestUser(t, a, "owner", RoleOwner)
	reader := createTestUser(t, a, "reader", RoleAdvisor)
	ctx := t.Context()
	cap := Budget{8, 240}
	b := BudgetOverride{"run-1", Budget{2, 90}}
	wantErr(t, a.db.SetBudget(ctx, reader.ID, b, cap), ErrForbidden)
	for _, bad := range []Budget{{9, 1}, {1, 241}, {0, 1}, {1, -1}} {
		wantErr(t, a.db.SetBudget(ctx, owner.ID, BudgetOverride{b.RunID, bad}, cap), ErrInvalidBudget)
	}
	mustOK(t, a.db.SetBudget(ctx, owner.ID, BudgetOverride{b.RunID, cap}, cap))
	mustOK(t, a.db.SetBudget(ctx, owner.ID, b, cap))
	got, err := a.db.Budget(ctx, b.RunID)
	mustOK(t, err)
	equal(t, got, b.Budget)
	wantErr(t, a.db.RecordLineage(ctx, reader.ID, "run-1-r1", b.RunID), ErrForbidden)
	wantErr(t, a.db.RecordLineage(ctx, owner.ID, b.RunID, b.RunID), ErrInvalidRecord)
	mustOK(t, a.db.RecordLineage(ctx, owner.ID, "run-1-r1", b.RunID))
	if err := a.db.RecordLineage(ctx, owner.ID, "run-1-r1", "other"); err == nil {
		t.Fatal("overwrote parent")
	}
	parent, err := a.db.ParentRun(ctx, "run-1-r1")
	mustOK(t, err)
	equal(t, parent, b.RunID)
	wantEvents(t, a.db, AuditUserCreated, AuditUserCreated, AuditBudgetUpdated, AuditBudgetUpdated, AuditChildRunScaffolded)
}

func TestDBUsersAndAppearanceIsolation(t *testing.T) {
	a := testAuth(t)
	ctx := t.Context()
	owner := createTestUser(t, a, "owner", RoleOwner)
	reader := createTestUser(t, a, "reader", RoleAdvisor)
	users, err := a.db.Users(ctx)
	mustOK(t, err)
	if !slices.Equal(users, []User{owner, reader}) {
		t.Fatal("user list mismatch")
	}
	user, err := a.db.UserByLogin(ctx, reader.Login)
	mustOK(t, err)
	equal(t, user, reader)
	prefs := AppearancePreferences{Preset: "light", SurfaceTone: -2, Accent: "terracotta", Contrast: "crisp",
		ActiveThemeID: "paper", CustomThemes: []CustomTheme{{"paper", "Paper", "light", -2, "terracotta", "crisp"}}}
	mustOK(t, a.db.SetPreferences(ctx, reader.ID, prefs))
	wantErr(t, a.db.SetPreferences(ctx, reader.ID, AppearancePreferences{}), ErrInvalidPreferences)
	got, err := a.db.Preferences(ctx, reader.ID)
	mustOK(t, err)
	checkPreferences(t, got, prefs)
	defaults, err := a.db.Preferences(ctx, owner.ID)
	mustOK(t, err)
	checkPreferences(t, defaults, AppearancePreferences{Preset: "dark", Accent: "neutral", Contrast: "standard"})
	data, err := json.Marshal(users)
	mustOK(t, err)
	if strings.Contains(string(data), "password") || strings.Contains(string(data), "argon2") {
		t.Fatal("credential in user list")
	}
	wantEvents(t, a.db, AuditUserCreated, AuditUserCreated, AuditPrefsUpdated)
}

func TestDBAuditFailureRollsBackWrites(t *testing.T) {
	a := testAuth(t)
	ctx := t.Context()
	u := createTestUser(t, a, "reader", RoleAdvisor)
	_, err := a.db.sql.Exec(`CREATE TRIGGER reject_audit BEFORE INSERT ON audit_log BEGIN SELECT RAISE(ABORT,'unavailable'); END`)
	mustOK(t, err)
	_, err = a.db.AddProposal(ctx, u.ID, Proposal{Title: "test", Body: "test"})
	if err == nil {
		t.Fatal("committed unaudited proposal")
	}
	items, err := a.db.Proposals(ctx)
	mustOK(t, err)
	equal(t, len(items), 0)
	_, err = a.Login(ctx, u.Login, testPassword, testIP)
	if err == nil {
		t.Fatal("committed unaudited session")
	}
	var sessions int
	mustOK(t, a.db.sql.QueryRow("SELECT count(*) FROM sessions").Scan(&sessions))
	equal(t, sessions, 0)
	wantEvents(t, a.db, AuditUserCreated)
}
