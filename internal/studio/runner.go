package studio

import (
	"bytes"
	"context"
	"crypto/rand"
	"database/sql"
	"encoding/json/jsontext"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strconv"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"golang.org/x/sys/unix"
)

var errRunner = errors.New("runner unavailable")

type Capabilities struct {
	Mode       string   `json:"mode"`
	Stages     []string `json:"stages"`
	HintWrites bool     `json:"hint_writes"`
}

type RunnerConfig struct {
	ARBin, ClearancePolicy, LeanRoot, TelemetryDB, PaperCommand string
}

type Launch struct {
	ID, RunDir, Stage string
	Budget, Cap       Budget
}

type RunnerAdapter interface {
	Capabilities() Capabilities
	Start(context.Context, Launch) error
	Stop(context.Context, string) error
	Running(string) bool
	Close()
}

type ReadOnlyAdapter struct{}

func (ReadOnlyAdapter) Capabilities() Capabilities {
	return Capabilities{Mode: "readonly", Stages: []string{}}
}
func (ReadOnlyAdapter) Start(context.Context, Launch) error { return errRunner }
func (ReadOnlyAdapter) Stop(context.Context, string) error  { return errRunner }
func (ReadOnlyAdapter) Running(string) bool                 { return false }
func (ReadOnlyAdapter) Close()                              {}

type controls struct {
	scanner  *Scanner
	db       *DB
	runner   RunnerAdapter
	readonly bool
}

type actionResult struct {
	RunID             string `json:"run_id"`
	RequiresAdmission bool   `json:"requires_admission"`
}

func (c *controls) scan(ctx context.Context, id string) (*snapshot, error) {
	r, err := c.scanner.Scan(id)
	if err != nil {
		return nil, err
	}
	r.Running = c.runner.Running(id)
	budget, err := c.db.Budget(ctx, id)
	if err == nil {
		r.EffectiveBudget = budget
	} else if !errors.Is(err, sql.ErrNoRows) {
		return nil, err
	}
	parent, err := c.db.ParentRun(ctx, id)
	if err != nil && !errors.Is(err, sql.ErrNoRows) {
		return nil, err
	}
	r.ParentRunID = parent
	return r, nil
}

func allowedStage(stage string) bool {
	return stage == "admit" || stage == "proof-run" || stage == "paper-run"
}

func (c *controls) start(ctx context.Context, r *snapshot, stage string) error {
	if !allowedStage(stage) {
		return ErrInvalidRecord
	}
	if stage == "proof-run" && !r.Eligible {
		return errRunner
	}
	if !r.IntegrityOK || r.Stages[0] != "complete" {
		return errConflict
	}
	dir := filepath.Join(c.scanner.root.Name(), r.ID)
	var override Budget
	if r.EffectiveBudget != r.BudgetCap {
		override = r.EffectiveBudget
	}
	return c.runner.Start(ctx, Launch{ID: r.ID, RunDir: dir, Stage: stage, Budget: override, Cap: r.BudgetCap})
}

type runAction struct {
	id, action, stage string
	actor             int64
}

func (c *controls) act(ctx context.Context, a runAction) (actionResult, error) {
	out := actionResult{RunID: a.id}
	if c.readonly || c.runner.Capabilities().Mode == "readonly" {
		return out, errRunner
	}
	r, err := c.scan(ctx, a.id)
	if err != nil {
		return out, err
	}
	entry := AuditEntry{ActorID: a.actor, RunID: a.id}
	switch a.action {
	case "start":
		entry.Event = AuditStageStarted
		err = c.start(ctx, r, a.stage)
	case "stop":
		entry.Event = AuditStageStopped
		err = c.runner.Stop(ctx, a.id)
	case "restart":
		entry.Event = AuditStageRestarted
		out, err = c.restart(ctx, r, a)
	default:
		return out, ErrInvalidRecord
	}
	if err != nil {
		return out, err
	}
	return out, c.db.AppendAudit(context.WithoutCancel(ctx), entry)
}

func (c *controls) restart(ctx context.Context, r *snapshot, a runAction) (actionResult, error) {
	if a.stage == "" {
		a.stage = "proof-run"
	}
	if !allowedStage(a.stage) {
		return actionResult{}, ErrInvalidRecord
	}
	if r.Running {
		if err := c.runner.Stop(ctx, a.id); err != nil {
			return actionResult{}, err
		}
		var err error
		r, err = c.scan(ctx, a.id)
		if err != nil {
			return actionResult{}, err
		}
	}
	if r.freshForLaunch() {
		return actionResult{RunID: r.ID}, c.start(ctx, r, a.stage)
	}
	child, err := c.scaffold(ctx, r, a.actor)
	return actionResult{RunID: child, RequiresAdmission: true}, err
}

func copyIntake(src, dst *os.Root) error {
	remaining := int64(maxRunBytes)
	return fs.WalkDir(src.FS(), ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if path == "." || path == "problem.json" {
			return nil
		}
		if d.IsDir() {
			return dst.Mkdir(path, 0700)
		}
		data, err := readArtifact(src, path, min(remaining, 32<<20))
		if err != nil {
			return err
		}
		remaining -= int64(len(data))
		return exclusiveCopy(dst, path, data)
	})
}

func exclusiveCopy(dst *os.Root, path string, data []byte) error {
	f, err := dst.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL|unix.O_NOFOLLOW, 0600)
	if err != nil {
		return err
	}
	_, err = f.Write(data)
	return errors.Join(err, f.Close())
}

func (c *controls) prepareChild(r *snapshot, draft *os.Root, id string) error {
	parent, err := c.scanner.open(r.ID)
	if err != nil {
		return err
	}
	defer parent.Close()
	intake, err := openChild(parent, "01_intake")
	if err != nil {
		return err
	}
	defer intake.Close()
	if err := draft.Mkdir("01_intake", 0700); err != nil {
		return err
	}
	dst, err := openChild(draft, "01_intake")
	if err != nil {
		return err
	}
	defer dst.Close()
	if err := copyIntake(intake, dst); err != nil {
		return err
	}
	return rebindChild(intake, dst, r, id)
}

func rebindChild(src, dst *os.Root, r *snapshot, id string) error {
	var p admission.Problem
	data, err := readArtifact(src, "problem.json", 32<<20)
	if err != nil || sha(data) != r.Files[admission.ProblemPath] || novelty.Decode(data, &p) != nil {
		return errConflict
	}
	challenge, err := readArtifact(dst, "Challenge.lean", 32<<20)
	if err != nil || sha(challenge) != p.ChallengeSHA256 || p.RunID != r.ID {
		return errConflict
	}
	rebound, err := withRunID(data, id)
	if err != nil {
		return err
	}
	return exclusiveCopy(dst, "problem.json", rebound)
}

// Preserve every other byte of the already closed-decoded intake, including
// whitespace and any nested field that happens to have the same name.
func withRunID(data []byte, id string) ([]byte, error) {
	dec := jsontext.NewDecoder(bytes.NewReader(data))
	if _, err := dec.ReadToken(); err != nil {
		return nil, err
	}
	for dec.PeekKind() != '}' {
		key, err := dec.ReadToken()
		if err != nil {
			return nil, err
		}
		match := key.String() == "run_id"
		value, err := dec.ReadValue()
		if err != nil {
			return nil, err
		}
		if match {
			end := int(dec.InputOffset())
			out := append([]byte{}, data[:end-len(value)]...)
			out = strconv.AppendQuote(out, id)
			return append(out, data[end:]...), nil
		}
	}
	return nil, errConflict
}

func (c *controls) childID(parent string) (string, error) {
	for n := 1; ; n++ {
		id := fmt.Sprintf("%s-r%d", parent, n)
		if !validRunID(id) {
			return "", ErrInvalidRecord
		}
		_, err := c.scanner.root.Lstat(id)
		if errors.Is(err, fs.ErrNotExist) {
			return id, nil
		}
		if err != nil {
			return "", err
		}
	}
}

// Publish a complete intake only. RENAME_NOREPLACE protects an existing child
// (even an empty directory) if another controller races the chosen suffix.
func (c *controls) scaffold(ctx context.Context, r *snapshot, actor int64) (string, error) {
	if r.Stages[0] != "complete" {
		return "", errConflict
	}
	id, err := c.childID(r.ID)
	if err != nil {
		return "", err
	}
	root := c.scanner.root
	tmp := ".studio-" + rand.Text()
	if err := root.Mkdir(tmp, 0700); err != nil {
		return "", err
	}
	defer root.RemoveAll(tmp)
	draft, err := openChild(root, tmp)
	if err != nil {
		return "", err
	}
	defer draft.Close()
	if err := c.prepareChild(r, draft, id); err != nil {
		return "", err
	}
	dir, err := root.Open(".")
	if err != nil {
		return "", err
	}
	defer dir.Close()
	err = c.db.transaction(context.WithoutCancel(ctx), func(tx *sql.Tx) error {
		if err := checkActor(ctx, tx, actor, true); err != nil {
			return err
		}
		if _, err := tx.ExecContext(ctx, `INSERT INTO run_lineage(run_id,parent_run_id,actor_id) VALUES(?,?,?)`, id, r.ID, actor); err != nil {
			return err
		}
		if err := writeAudit(ctx, tx, AuditEntry{Event: AuditChildRunScaffolded, ActorID: actor, RunID: id}); err != nil {
			return err
		}
		fd := int(dir.Fd())
		return unix.Renameat2(fd, tmp, fd, id, unix.RENAME_NOREPLACE)
	})
	return id, err
}
