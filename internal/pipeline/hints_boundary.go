package pipeline

import (
	"bytes"
	json "encoding/json/v2"
	"errors"
	"io"
	"io/fs"
	"os"
	"strings"
	"sync"
	"syscall"
	"time"
	"unicode"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

const (
	hintLog        = "hints.jsonl"
	hintInbox      = proofDir + "/hints_inbox.json"
	hintACK        = proofDir + "/hints_ack.jsonl"
	fastPassHints  = proofDir + "/.fastpass_delivered_hints.json"
	fastPassSource = "fast_pass_controller"
)

// Serialize controller boundaries (including ACK ingestion). The log flock
// additionally serializes the entire read/fold/append with Studio processes.
var hintsMu sync.Mutex

// HintContext identifies the evidence the author was looking at when queuing a hint.
type HintContext struct {
	Stage          int    `json:"stage,omitzero"`
	DeclarationID  string `json:"declaration_id,omitzero"`
	Anchor         string `json:"anchor,omitzero"`
	RevisionSHA256 string `json:"revision_sha256,omitzero"`
}

func validHintReference(s string) bool {
	return utf8.ValidString(s) && utf8.RuneCountInString(s) <= 256 && strings.IndexFunc(s, unicode.IsControl) < 0 &&
		!strings.Contains(s, "..") && !strings.HasPrefix(s, "/") && !strings.Contains(s, `\`)
}

// Valid checks optional context both at Studio submission and on disk replay.
// Studio separately binds a supplied revision to the actual target artifact.
func (c *HintContext) Valid() bool {
	return c == nil || c.Stage >= 0 && c.Stage <= 7 && validHintReference(c.Anchor) && validHintReference(c.DeclarationID) &&
		(c.RevisionSHA256 == "" || shaPattern.MatchString(c.RevisionSHA256))
}

// HintEvent is the wire contract shared by the controller and Studio. Source
// is private to the ACK log; root lifecycle events never repeat hint prose.
type HintEvent struct {
	HintID     string       `json:"hint_id"`
	Status     string       `json:"status"`
	ActorLogin string       `json:"actor_login,omitzero"`
	Body       string       `json:"body,omitzero"`
	Wave       int          `json:"wave"`
	Timestamp  string       `json:"ts_utc"`
	Context    *HintContext `json:"context,omitzero"`
	Source     string       `json:"source,omitzero"`
}

func (e HintEvent) valid() bool {
	if strings.TrimSpace(e.HintID) == "" || e.Wave < 0 || !e.Context.Valid() {
		return false
	}
	if e.Timestamp == "" {
		return true
	}
	_, err := time.Parse(time.RFC3339Nano, e.Timestamp)
	return err == nil
}

func hintIdentity(root *os.Root, name string, f *os.File) (os.FileInfo, error) {
	st, err := f.Stat()
	if err != nil || !regular(st) || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) || st.Mode() != 0600 || st.Size() > maxSource {
		return nil, errUnsafe
	}
	after, err := inspect(root, name)
	if err != nil || !os.SameFile(st, after) {
		return nil, errRotated
	}
	return st, nil
}

func lockHints(root *os.Root, name string, appendOnly bool) (*os.File, error) {
	before, err := inspect(root, name)
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return nil, err
	}
	flags, how := os.O_RDONLY, syscall.LOCK_SH
	if appendOnly {
		flags, how = os.O_RDWR|os.O_APPEND|os.O_CREATE, syscall.LOCK_EX
	}
	f, err := root.OpenFile(name, flags|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0600)
	if err != nil {
		return nil, err
	}
	// A writer holding a lock cannot stall the controller indefinitely.
	for range 50 {
		err = syscall.Flock(int(f.Fd()), how|syscall.LOCK_NB)
		if !errors.Is(err, syscall.EWOULDBLOCK) {
			break
		}
		time.Sleep(2 * time.Millisecond)
	}
	st, check := hintIdentity(root, name, f)
	if err != nil || check != nil || before != nil && !os.SameFile(before, st) {
		f.Close()
		return nil, errors.Join(errRotated, err, check)
	}
	return f, nil
}

func hintBytes(root *os.Root, name string, f *os.File) ([]byte, error) {
	st, err := hintIdentity(root, name, f)
	if err != nil {
		return nil, err
	}
	data, err := io.ReadAll(io.NewSectionReader(f, 0, st.Size()))
	after, check := hintIdentity(root, name, f)
	if err != nil || check != nil || int64(len(data)) != st.Size() || after.Size() != st.Size() {
		return nil, errRotated
	}
	return data, nil
}

func parseHints(raw []byte) ([]HintEvent, error) {
	out := []HintEvent{}
	for line := range bytes.SplitSeq(raw, []byte{'\n'}) {
		if len(bytes.TrimSpace(line)) == 0 {
			continue
		}
		// Legacy Studio rows can omit wave/time, and ACKs can omit status.
		// Keep those omissions local to JSONL, not the full worker inbox.
		var row struct {
			HintEvent
			Status    string  `json:"status,omitzero"`
			Wave      *int    `json:"wave,omitzero"`
			Timestamp *string `json:"ts_utc,omitzero"`
		}
		if novelty.Decode(line, &row) != nil || row.Wave == nil && (row.Status == "" || row.Status == "acknowledged") {
			return nil, errors.New("invalid proof hint record")
		}
		event := row.HintEvent
		event.Status = row.Status
		if row.Wave != nil {
			event.Wave = *row.Wave
		}
		if row.Timestamp != nil {
			event.Timestamp = *row.Timestamp
		}
		if !event.valid() {
			return nil, errors.New("invalid proof hint record")
		}
		out = append(out, event)
	}
	return out, nil
}

// ReadHints returns the complete append-only Studio history.
func ReadHints(root *os.Root) ([]HintEvent, error) {
	hintsMu.Lock()
	defer hintsMu.Unlock()
	f, err := lockHints(root, hintLog, false)
	if errors.Is(err, fs.ErrNotExist) {
		return []HintEvent{}, nil
	}
	if err != nil {
		return nil, err
	}
	defer f.Close()
	data, err := hintBytes(root, hintLog, f)
	if err != nil {
		return nil, err
	}
	events, err := parseHints(data)
	if err != nil {
		return nil, err
	}
	if _, err := foldHints(events); err != nil {
		return nil, err
	}
	return events, nil
}

// Preserve even an unterminated final Studio record. One append per batch;
// never open an existing log for truncation or silently discard a torn row.
func appendHints(root *os.Root, name string, f *os.File, previous []byte, events []HintEvent) error {
	if len(events) == 0 {
		return nil
	}
	var data bytes.Buffer
	if len(previous) > 0 && previous[len(previous)-1] != '\n' {
		data.WriteByte('\n')
	}
	for _, event := range events {
		line, err := json.Marshal(event)
		if err != nil {
			return err
		}
		data.Write(line)
		data.WriteByte('\n')
		if len(previous)+data.Len() > maxSource {
			return errUnsafe
		}
	}
	st, err := hintIdentity(root, name, f)
	if err != nil || st.Size() != int64(len(previous)) {
		return errRotated
	}
	if _, err := f.Write(data.Bytes()); err != nil {
		return err
	}
	if err := f.Sync(); err != nil {
		return err
	}
	_, err = hintIdentity(root, name, f)
	return err
}

// AppendHint is Studio's append-only producer interface.
func AppendHint(root *os.Root, event HintEvent) error {
	if !event.valid() {
		return errors.New("invalid proof hint record")
	}
	hintsMu.Lock()
	defer hintsMu.Unlock()
	f, err := lockHints(root, hintLog, true)
	if err != nil {
		return err
	}
	defer f.Close()
	raw, err := hintBytes(root, hintLog, f)
	if err != nil {
		return err
	}
	events, err := parseHints(raw)
	if err != nil {
		return err
	}
	if _, err := foldHints(append(events, event)); err != nil {
		return err
	}
	return appendHints(root, hintLog, f, raw, []HintEvent{event})
}

type hintQueue struct {
	order []string
	items map[string]HintEvent
	last  map[string]HintEvent
}

func foldHints(events []HintEvent) (hintQueue, error) {
	q := hintQueue{items: map[string]HintEvent{}, last: map[string]HintEvent{}}
	for _, e := range events {
		id := e.HintID
		prev := q.last[id]
		if strings.TrimSpace(id) == "" || e.Wave < 0 || e.Source != "" {
			return q, errors.New("invalid proof hint identity")
		}
		switch {
		case prev.Status == "" && (e.Status == "queued" || e.Status == "delivered" && e.Body != ""):
			q.order = append(q.order, id)
			q.items[id] = e
		case prev.Status == "queued" && e.Status == "delivered", prev.Status == "delivered" && e.Status == "acknowledged":
			if e.Body != "" || e.Context != nil || e.ActorLogin != "" {
				return q, errors.New("unexpected lifecycle payload")
			}
		default:
			return q, errors.New("invalid proof hint transition")
		}
		q.last[id] = e
	}
	return q, nil
}

// The controller stores an array of the exact IDs injected into the Fast Pass,
// never a snapshot of everything that happened to arrive before harvest.
func fastPassDelivery(root *os.Root) (map[string]bool, error) {
	f, err := lockHints(root, fastPassHints, false)
	if errors.Is(err, fs.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	defer f.Close()
	data, err := hintBytes(root, fastPassHints, f)
	var ids []string
	if err != nil || novelty.Decode(data, &ids) != nil || ids == nil {
		return nil, errors.New("invalid Fast Pass delivery")
	}
	out := map[string]bool{}
	for _, id := range ids {
		if id == "" || out[id] {
			return nil, errors.New("duplicate or empty Fast Pass hint")
		}
		out[id] = true
	}
	return out, nil
}

func (q hintQueue) ingest(root *os.Root, wave int) (map[string]int, error) {
	fast, err := fastPassDelivery(root)
	if err != nil {
		return nil, err
	}
	for id := range fast {
		last := q.last[id]
		if last.Status != "delivered" && last.Status != "acknowledged" || last.Wave > 1 || wave < 1 {
			return nil, errors.New("unknown or premature Fast Pass ACK")
		}
	}
	acked := map[string]int{}
	f, err := lockHints(root, hintACK, len(fast) != 0)
	if errors.Is(err, fs.ErrNotExist) && len(fast) == 0 {
		return acked, nil
	}
	if err != nil {
		return nil, err
	}
	defer f.Close()
	raw, err := hintBytes(root, hintACK, f)
	if err != nil {
		return nil, err
	}
	acks, err := parseHints(raw)
	if err != nil {
		return nil, err
	}
	for _, a := range acks {
		switch a.Source {
		case "", "strategist_controller", fastPassSource: // Studio v2 ACKs omit source.
		default:
			return nil, errors.New("unknown hint ACK source")
		}
		last := q.last[a.HintID]
		if last.Status != "delivered" && last.Status != "acknowledged" || a.Wave < last.Wave || a.Wave > wave ||
			a.Status != "" && a.Status != "acknowledged" || a.Body != "" || a.Context != nil || a.ActorLogin != "" ||
			(a.Source == fastPassSource) != fast[a.HintID] || a.Source == fastPassSource && a.Wave != 1 {
			return nil, errors.New("unknown, mismatched or premature hint ACK")
		}
		if _, exists := acked[a.HintID]; exists {
			return nil, errors.New("duplicate hint ACK")
		}
		acked[a.HintID] = a.Wave
	}
	var batch []HintEvent
	for _, id := range q.order {
		if !fast[id] {
			continue
		}
		if _, ok := acked[id]; !ok {
			batch = append(batch, HintEvent{HintID: id, Status: "acknowledged", Wave: 1, Timestamp: time.Now().UTC().Format(time.RFC3339Nano), Source: fastPassSource})
			acked[id] = 1
		}
	}
	return acked, appendHints(root, hintACK, f, raw, batch)
}

func syncHintsAtBoundary(root *os.Root, wave int) error {
	hintsMu.Lock()
	defer hintsMu.Unlock()
	if wave < 0 {
		return errors.New("negative hint wave")
	}
	pin, err := proof.PinDir(root.Name())
	if err != nil {
		return err
	}
	defer pin.Close()
	// A caller can retain an os.Root across a directory rename. Never
	// read that root's history and write the inbox to its replacement.
	original, e1 := root.Stat(".")
	current, e2 := os.Lstat(root.Name())
	if e1 != nil || e2 != nil || !os.SameFile(original, current) || pin.Verify() != nil {
		return errRotated
	}
	if err := checkDir(root, proofDir); err != nil {
		return err
	}
	f, err := lockHints(root, hintLog, true)
	if err != nil {
		return err
	}
	defer f.Close()
	raw, err := hintBytes(root, hintLog, f)
	if err != nil {
		return err
	}
	events, err := parseHints(raw)
	if err != nil {
		return err
	}
	q, err := foldHints(events)
	if err != nil {
		return err
	}
	acked, err := q.ingest(root, wave)
	if err != nil {
		return err
	}
	inbox, changes := []HintEvent{}, []HintEvent{}
	for _, id := range q.order {
		if q.last[id].Status == "acknowledged" {
			continue
		}
		e := HintEvent{HintID: id, Wave: wave, Timestamp: time.Now().UTC().Format(time.RFC3339Nano)}
		if w, ok := acked[id]; ok {
			e.Wave, e.Status = w, "acknowledged"
			changes = append(changes, e)
			continue
		}
		if q.last[id].Status == "queued" {
			e.Status = "delivered"
			changes = append(changes, e)
		}
		item := q.items[id]
		item.Status = "delivered"
		inbox = append(inbox, item)
	}
	data, err := json.Marshal(inbox)
	if err != nil || len(data) > maxSource {
		return errUnsafe
	}
	old, err := pin.ReadFile(hintInbox, maxSource)
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	if err := appendHints(root, hintLog, f, raw, changes); err != nil {
		return err
	}
	if bytes.Equal(data, old) {
		return pin.Verify()
	}
	return pin.WriteAtomic(hintInbox, data)
}
