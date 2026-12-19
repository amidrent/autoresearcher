package studio

import (
	"context"
	"database/sql"
	"errors"
	"os"
	"regexp"
	"strings"
	"sync"
	"time"

	"autoresearcher/internal/pipeline"
)

var (
	errReadOnly      = errors.New("runs_readonly")
	errHintConflict  = errors.New("idempotency_conflict")
	errStaleRevision = errors.New("stale_revision")
	hintKey          = regexp.MustCompile(`^[\x20-\x7e]{1,128}$`)
)

type HintInput struct {
	Key     string                `json:"idempotency_key"`
	Body    string                `json:"body"`
	Context *pipeline.HintContext `json:"context,omitempty"`
}

func sameContext(a, b *pipeline.HintContext) bool {
	return a == b || a != nil && b != nil && *a == *b
}

type hintStore struct {
	scanner  *Scanner
	db       *DB
	readonly bool
	locks    sync.Map
}

func (h *hintStore) lock(id string) func() {
	v, _ := h.locks.LoadOrStore(id, &sync.Mutex{})
	mu := v.(*sync.Mutex)
	mu.Lock()
	return mu.Unlock
}

func (h *hintStore) list(id string) ([]pipeline.HintEvent, error) {
	root, err := h.scanner.open(id)
	if err != nil {
		return nil, err
	}
	defer root.Close()
	return pipeline.ReadHints(root)
}

func hintFor(id, login string, input HintInput) (pipeline.HintEvent, error) {
	if !hintKey.MatchString(input.Key) || strings.TrimSpace(input.Key) == "" || strings.TrimSpace(input.Body) == "" || !input.Context.Valid() {
		return pipeline.HintEvent{}, ErrInvalidRecord
	}
	return pipeline.HintEvent{
		HintID: "h_" + sha([]byte(id + ":" + login + ":" + input.Key))[:24],
		Status: "queued", ActorLogin: login, Body: input.Body, Context: input.Context,
		Timestamp: time.Now().UTC().Format(time.RFC3339Nano),
	}, nil
}

// Audit uniqueness is enforced in SQLite; the filesystem append is serialized
// per run. Only an identical retry can recover the queued event after ACK.
func (h *hintStore) queue(ctx context.Context, id string, user User, input HintInput) (pipeline.HintEvent, error) {
	event, err := hintFor(id, user.Login, input)
	if err != nil {
		return pipeline.HintEvent{}, err
	}
	if h.readonly {
		return pipeline.HintEvent{}, errReadOnly
	}
	root, err := h.scanner.open(id)
	if err != nil {
		return pipeline.HintEvent{}, err
	}
	defer root.Close()
	unlock := h.lock(id)
	defer unlock()
	// Resolve against this pinned run before taking the global SQLite write lock.
	var file string
	if c := event.Context; c != nil && c.RevisionSHA256 != "" {
		file = scanEvidence(root, id).hintPath(c)
	}
	// BEGIN IMMEDIATE also serializes retries through independent DB handles.
	// If the audit fails, the file survives for startup reconciliation.
	err = h.db.transaction(ctx, func(tx *sql.Tx) error {
		if err := checkActor(ctx, tx, user.ID, false); err != nil {
			return err
		}
		stored, err := appendOnce(root, event, file)
		if err != nil {
			return err
		}
		event = stored
		return writeAudit(ctx, tx, AuditEntry{Event: AuditHintQueued, RunID: id, ActorID: user.ID, HintID: event.HintID})
	})
	return event, err
}

func appendOnce(root *os.Root, event pipeline.HintEvent, file string) (pipeline.HintEvent, error) {
	events, err := pipeline.ReadHints(root)
	if err != nil {
		return pipeline.HintEvent{}, err
	}
	for _, prior := range events {
		if prior.HintID != event.HintID || prior.Status != "queued" {
			continue
		}
		if prior.Body != event.Body || !sameContext(prior.Context, event.Context) {
			return pipeline.HintEvent{}, errHintConflict
		}
		return prior, nil
	}
	// A retry remains valid after edits. For a new hint recheck the actual
	// target in case it changed while waiting for the write lock.
	if !currentHintRevision(root, file, event.Context) {
		return pipeline.HintEvent{}, errStaleRevision
	}
	return event, pipeline.AppendHint(root, event)
}

func currentHintRevision(root *os.Root, file string, c *pipeline.HintContext) bool {
	if c == nil || c.RevisionSHA256 == "" {
		return true
	}
	if file == "" {
		return false
	}
	b, err := readArtifact(root, file, artifactLimit(file))
	return err == nil && sha(b) == c.RevisionSHA256
}

func (h *hintStore) reconcile(ctx context.Context) error {
	ids, err := h.scanner.IDs()
	if err != nil {
		return err
	}
	for _, id := range ids {
		events, err := h.list(id)
		if err != nil {
			return err
		}
		for _, event := range events {
			if err := h.recoverEvent(ctx, id, event); err != nil {
				return err
			}
		}
	}
	return nil
}

func (h *hintStore) recoverEvent(ctx context.Context, id string, event pipeline.HintEvent) error {
	if event.Status != "queued" {
		return nil
	}
	user, err := h.db.UserByLogin(ctx, event.ActorLogin)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return err
	}
	return h.db.AppendAudit(ctx, AuditEntry{Event: AuditHintReconciled, ActorID: user.ID, RunID: id, HintID: event.HintID})
}
