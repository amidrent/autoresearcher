package pipeline

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"sync"
	"syscall"
	"testing"

	"autoresearcher/internal/novelty"
)

func hintRoot(t *testing.T) *os.Root {
	t.Helper()
	root, err := openDir(t.TempDir())
	must(t, err)
	t.Cleanup(func() { root.Close() })
	must(t, root.Mkdir(proofDir, 0700))
	return root
}

func inbox(t *testing.T, root *os.Root) []HintEvent {
	t.Helper()
	raw, err := root.ReadFile(hintInbox)
	must(t, err)
	var entries []HintEvent
	must(t, novelty.Decode(raw, &entries))
	if entries == nil {
		t.Fatal("null inbox")
	}
	return entries
}

func TestHintClosedStudioWire(t *testing.T) {
	for _, ctx := range []*HintContext{nil, {}, {Anchor: "Challenge.lean#L1"}} {
		queued := HintEvent{HintID: "h1", Status: "queued", ActorLogin: "advisor", Body: "a < b && c > d", Context: ctx}
		// Studio uses encoding/json v1; worker snapshots use closed v2 decoding.
		raw, err := json.Marshal(queued)
		must(t, err)
		events, err := parseHints(raw)
		must(t, err)
		if !reflect.DeepEqual(events, []HintEvent{queued}) {
			t.Fatal(events)
		}
		root := hintRoot(t)
		must(t, root.WriteFile(hintLog, raw, 0600))
		must(t, syncHintsAtBoundary(root, 1))
		queued.Status = "delivered"
		if got := inbox(t, root); !reflect.DeepEqual(got, []HintEvent{queued}) {
			t.Fatal(got)
		}
	}
}

func TestHintRejectsInvalidStudioRecords(t *testing.T) {
	root := hintRoot(t)
	for _, member := range []string{
		`"other":1`, `"wave":null`, `"wave":-1`, `"wave":1,"wave":2`, `"ts_utc":"yesterday"`,
		`"context":null`, `"context":{"Stage":1}`, `"context":{"stage":8}`, `"context":{"unknown":1}`,
		`"context":{"stage":4,"stage":5}`, `"context":{"anchor":"../outside"}`, `"context":{"revision_sha256":""}`,
		`"context":{"revision_sha256":"short"}`, `"source":"strategist_controller"`,
	} {
		raw := []byte(`{"hint_id":"h1","status":"queued","body":"idea",` + member + `}`)
		must(t, root.WriteFile(hintLog, raw, 0600))
		if _, err := ReadHints(root); err == nil || syncHintsAtBoundary(root, 1) == nil {
			t.Fatalf("accepted invalid record %s", raw)
		}
	}
	must(t, root.WriteFile(hintLog, nil, 0600))
	if AppendHint(root, HintEvent{HintID: "h1", Status: "queued", Body: "idea", Context: &HintContext{Stage: -1}}) == nil {
		t.Fatal("appended invalid context")
	}
}

func TestHintFastPassBoundary(t *testing.T) {
	root := hintRoot(t)
	first := []byte(`{"hint_id":"H1","status":"queued","body":"first"}`)
	must(t, root.WriteFile(hintLog, first, 0600))
	ctx := &HintContext{Stage: 4, DeclarationID: "Solution.result", Anchor: "Solution/Main.lean#L3", RevisionSHA256: digest([]byte("proof"))}
	h := HintEvent{HintID: "H2", Status: "queued", ActorLogin: "author", Body: "a\nb", Context: ctx}
	must(t, AppendHint(root, h))
	must(t, syncHintsAtBoundary(root, 1))
	h.Status = "delivered"
	if got := inbox(t, root); len(got) != 2 || !reflect.DeepEqual(got[1], h) {
		t.Fatal(got)
	}
	must(t, publish(root, fastPassHints, []string{"H1", "H2"}))
	must(t, AppendHint(root, HintEvent{HintID: "later", Status: "queued", Body: "another idea"}))
	must(t, syncHintsAtBoundary(root, 1))
	before, err := root.Stat(hintInbox)
	must(t, err)
	must(t, syncHintsAtBoundary(root, 2))
	after, err := root.Stat(hintInbox)
	must(t, err)
	if !os.SameFile(before, after) {
		t.Fatal("idle boundary rewrote inbox")
	}
	if got := inbox(t, root); len(got) != 1 || got[0].HintID != "later" {
		t.Fatal(got)
	}
	raw, err := root.ReadFile(hintACK)
	must(t, err)
	acks, err := parseHints(raw)
	must(t, err)
	if len(acks) != 2 || acks[0].HintID != "H1" || acks[1].HintID != "H2" {
		t.Fatal(acks)
	}
	for _, e := range acks {
		if e.Source != "fast_pass_controller" || e.Wave != 1 || e.Timestamp == "" {
			t.Fatal(e)
		}
	}
	f, err := root.OpenFile(hintACK, os.O_WRONLY|os.O_APPEND, 0600)
	must(t, err)
	_, err = f.WriteString(`{"hint_id":"later","wave":2,"ts_utc":"2026-12-01T01:00:00Z"}`)
	must(t, err)
	must(t, f.Close())
	must(t, syncHintsAtBoundary(root, 2))
	if len(inbox(t, root)) != 0 {
		t.Fatal("stuck delivered hint")
	}
	history, err := ReadHints(root)
	must(t, err)
	if len(history) != 9 || history[8].Status != "acknowledged" || history[8].Wave != 2 {
		t.Fatal(history)
	}
	for _, e := range history {
		if e.Status != "queued" && (e.Body != "" || e.ActorLogin != "" || e.Context != nil || e.Source != "" || e.Timestamp == "") {
			t.Fatal(e)
		}
	}
	raw, err = root.ReadFile(hintLog)
	must(t, err)
	if !bytes.HasPrefix(raw, append(first, '\n')) {
		t.Fatal("history was not append-only")
	}
}

func TestHintRejectUnknownAndPremature(t *testing.T) {
	for _, tc := range []struct {
		name, path, wire string
		delivered        bool
	}{
		{"unknown", hintACK, `{"hint_id":"other","wave":1}`, true},
		{"queued", hintACK, `{"hint_id":"H1","wave":1}`, false},
		{"before-delivery", hintACK, `{"hint_id":"H1","wave":0}`, true},
		{"future", hintACK, `{"hint_id":"H1","wave":2}`, true},
		{"unknown-fast", fastPassHints, `["other"]`, true},
		{"queued-fast", fastPassHints, `["H1"]`, false},
		{"duplicate-fast", fastPassHints, `["H1","H1"]`, true},
		{"fake-fast", hintACK, `{"hint_id":"H1","wave":1,"source":"fast_pass_controller"}`, true},
		{"worker", hintACK, `{"hint_id":"H1","wave":1,"source":"formalizer"}`, true},
		{"duplicate-member", hintACK, `{"hint_id":"other","hint_id":"H1","wave":1}`, true},
		{"corrupt", hintACK, `broken`, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := hintRoot(t)
			must(t, AppendHint(root, HintEvent{HintID: "H1", Status: "queued", Body: "idea"}))
			if tc.delivered {
				must(t, syncHintsAtBoundary(root, 1))
			}
			before, err := root.ReadFile(hintLog)
			must(t, err)
			must(t, root.WriteFile(tc.path, []byte(tc.wire), 0600))
			if syncHintsAtBoundary(root, 1) == nil {
				t.Fatal("accepted invalid ACK")
			}
			after, err := root.ReadFile(hintLog)
			must(t, err)
			if !bytes.Equal(before, after) {
				t.Fatal("bad ACK changed history")
			}
		})
	}
}

func TestHintConcurrentBoundaries(t *testing.T) {
	root := hintRoot(t)
	var wg sync.WaitGroup
	errs := make(chan error, 64)
	for i := range 32 {
		wg.Go(func() { errs <- AppendHint(root, HintEvent{HintID: fmt.Sprint(i), Status: "queued", Body: "idea"}) })
		wg.Go(func() { errs <- syncHintsAtBoundary(root, 1) })
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		must(t, err)
	}
	must(t, syncHintsAtBoundary(root, 1))
	history, err := ReadHints(root)
	must(t, err)
	if len(history) != 64 || len(inbox(t, root)) != 32 {
		t.Fatal("lost or duplicated events")
	}
	_, err = foldHints(history)
	must(t, err)
	f, err := root.Open(hintLog)
	must(t, err)
	defer f.Close()
	must(t, syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB))
	if syncHintsAtBoundary(root, 1) == nil {
		t.Fatal("ignored another producer's lock")
	}
}

func TestHintRootReplaced(t *testing.T) {
	parent := t.TempDir()
	name := parent + "/run"
	must(t, os.Mkdir(name, 0700))
	root, err := openDir(name)
	must(t, err)
	defer root.Close()
	must(t, root.Mkdir(proofDir, 0700))
	must(t, AppendHint(root, HintEvent{HintID: "H1", Status: "queued", Body: "private"}))
	must(t, os.Rename(name, parent+"/old"))
	must(t, os.MkdirAll(name+"/"+proofDir, 0700))
	if syncHintsAtBoundary(root, 1) == nil {
		t.Fatal("inbox could escape the original run")
	}
	assertAbsent(t, name+"/"+hintInbox)
}

func TestHintRefusesAliasesAndInvalidHistory(t *testing.T) {
	for _, name := range []string{hintLog, hintACK, hintInbox, fastPassHints} {
		for _, kind := range []string{"hardlink", "symlink"} {
			t.Run(name+kind, func(t *testing.T) {
				root := hintRoot(t)
				must(t, root.WriteFile("other", []byte("[]"), 0600))
				if kind == "hardlink" {
					must(t, root.Link("other", name))
				} else {
					must(t, root.Symlink("other", name))
				}
				if syncHintsAtBoundary(root, 1) == nil {
					t.Fatal("accepted alias")
				}
				if name == hintLog && AppendHint(root, HintEvent{HintID: "H1", Status: "queued"}) == nil {
					t.Fatal("appended through alias")
				}
			})
		}
	}
	root := hintRoot(t)
	must(t, root.WriteFile(hintLog, []byte(`{"hint_id":"H1","status":"acknowledged"}`), 0600))
	if syncHintsAtBoundary(root, 1) == nil {
		t.Fatal("accepted root ACK before delivery")
	}
	must(t, root.Chmod(hintLog, 0644))
	if _, err := ReadHints(root); err == nil {
		t.Fatal("accepted public hints")
	}
}

func TestBoundaryRetainsUnacknowledgedDeliveries(t *testing.T) {
	root := hintRoot(t)
	must(t, syncHintsAtBoundary(root, 0))
	must(t, AppendHint(root, HintEvent{HintID: "H1", Status: "queued", Body: "a\nb"}))
	must(t, syncHintsAtBoundary(root, 0))
	must(t, AppendHint(root, HintEvent{HintID: "H2", Status: "queued", Body: "c"}))
	must(t, syncHintsAtBoundary(root, 1))
	got := inbox(t, root)
	if len(got) != 2 || got[0].Body != "a\nb" || got[1].Body != "c" {
		t.Fatal(got)
	}
	const ack = `{"hint_id":"H1","wave":1,"ts_utc":"2026-12-01T01:00:00Z"}` + "\n"
	// A mixed batch must fail atomically, not silently ignore a foreign ID.
	must(t, root.WriteFile(hintACK, []byte(ack+`{"hint_id":"unknown","wave":1}`), 0600))
	if syncHintsAtBoundary(root, 2) == nil || !reflect.DeepEqual(inbox(t, root), got) {
		t.Fatal("unknown ACK consumed a pending delivery")
	}
	must(t, root.WriteFile(hintACK, []byte(ack), 0600))
	for range 2 {
		must(t, syncHintsAtBoundary(root, 2))
	}
	got = inbox(t, root)
	if len(got) != 1 || got[0].HintID != "H2" {
		t.Fatal(got)
	}
	checkHintHistory(t, root)
}

func checkHintHistory(t *testing.T, root *os.Root) {
	t.Helper()
	events, err := ReadHints(root)
	must(t, err)
	if len(events) != 5 || events[1].Status != "delivered" || events[4].Status != "acknowledged" || events[4].HintID != "H1" {
		t.Fatal(events)
	}
}

func TestBoundaryPreservesQueuedContextUntilAcknowledged(t *testing.T) {
	root := hintRoot(t)
	must(t, root.WriteFile(hintLog, []byte(`{"hint_id":"legacy","status":"queued","body":"first"}`), 0600))
	ctx := &HintContext{Stage: 4, DeclarationID: "Solution.result", Anchor: "Solution/Main.lean#L3", RevisionSHA256: digest([]byte("proof"))}
	queued := HintEvent{HintID: "H1", Status: "queued", Body: "use induction", Context: ctx}
	must(t, AppendHint(root, queued))
	want := []HintEvent{{HintID: "legacy", Status: "delivered", Body: "first"}, queued}
	want[1].Status = "delivered"
	for wave := range 2 {
		must(t, syncHintsAtBoundary(root, wave))
		if items := inbox(t, root); !reflect.DeepEqual(items, want) {
			t.Fatal(items)
		}
	}
	must(t, root.WriteFile(hintACK, []byte(`{"hint_id":"H1","wave":2}`), 0600))
	must(t, syncHintsAtBoundary(root, 2))
	if items := inbox(t, root); !reflect.DeepEqual(items, want[:1]) {
		t.Fatal(items)
	}
	events, err := ReadHints(root)
	must(t, err)
	if len(events) != 5 || !reflect.DeepEqual(events[1], queued) {
		t.Fatal(events)
	}
	for i, change := range []HintEvent{{HintID: "H1", Status: "delivered"}, {HintID: "H1", Status: "acknowledged", Wave: 2}} {
		change.Timestamp = events[3+i].Timestamp
		if events[3+i] != change {
			t.Fatal(events[3+i])
		}
	}
}

func TestHintLogUnterminatedFinalLineAndPrivateMode(t *testing.T) {
	root := hintRoot(t)
	must(t, root.WriteFile(hintLog, []byte(`{"hint_id":"a","status":"queued","body":"first"}`), 0600))
	must(t, syncHintsAtBoundary(root, 0))
	events, err := ReadHints(root)
	must(t, err)
	if len(events) != 2 || events[1].Status != "delivered" {
		t.Fatal(events)
	}
	must(t, root.Chmod(hintLog, 0644))
	if AppendHint(root, HintEvent{HintID: "b", Status: "queued"}) == nil {
		t.Fatal("appended to permissive file")
	}
	must(t, root.Chmod(hintLog, 0600))
	must(t, root.WriteFile(hintLog, []byte(`{"hint_id":"a","status":"invalid"}`), 0600))
	if syncHintsAtBoundary(root, 1) == nil {
		t.Fatal("unknown state accepted")
	}
}

func TestHintBoundaryRefusesCorruptOrAliasedRecords(t *testing.T) {
	root := hintRoot(t)
	must(t, root.WriteFile(hintLog, []byte(`{"hint_id":"H1","status":"delivered","body":"kept"}`+"\n"), 0600))
	must(t, syncHintsAtBoundary(root, 1))
	if got := inbox(t, root); len(got) != 1 || got[0].Body != "kept" {
		t.Fatal(got)
	}
	must(t, root.WriteFile(hintACK, []byte("broken"), 0600))
	if syncHintsAtBoundary(root, 2) == nil {
		t.Fatal("accepted bad ack")
	}
	must(t, os.Link(filepath.Join(root.Name(), hintLog), filepath.Join(root.Name(), "other")))
	if AppendHint(root, HintEvent{}) == nil || syncHintsAtBoundary(root, 2) == nil {
		t.Fatal("accepted hard link")
	}
}
