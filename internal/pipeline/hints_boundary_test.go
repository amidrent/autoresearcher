package pipeline

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"reflect"
	"sync"
	"syscall"
	"testing"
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
	must(t, json.Unmarshal(raw, &entries))
	if entries == nil {
		t.Fatal("null inbox")
	}
	return entries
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
