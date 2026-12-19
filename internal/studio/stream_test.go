package studio

import (
	"bufio"
	"context"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"
	"testing/synctest"
	"time"
)

func assertClosed(t *testing.T, c *subscription) {
	t.Helper()
	select {
	case <-c.done:
	case <-time.After(time.Second):
		t.Fatal("stream not disconnected")
	}
}

func TestStreamLimitsAndSlowConsumer(t *testing.T) {
	b := NewBroker()
	defer b.Close()
	u := User{ID: 1, Role: RoleOwner}
	for range 5 {
		if b.subscribe(u, "") == nil {
			t.Fatal("early per-user limit")
		}
	}
	equal(t, b.subscribe(u, ""), nil)
	for id := 2; id <= 60; id++ {
		if b.subscribe(User{ID: int64(id), Role: RoleAdvisor}, "") == nil {
			t.Fatal("early global limit")
		}
	}
	equal(t, b.subscribe(User{ID: 61, Role: RoleOwner}, ""), nil)
	b.RevokeUser(1)
	client := b.subscribe(u, "")
	for range 64 {
		b.publish("runs", "run-id")
	}
	equal(t, len(client.queue), 64)
	equal(t, b.active(), true)
	b.publish("runs", "run-id")
	assertClosed(t, client)
	equal(t, b.active(), false)
	reset := b.subscribe(u, "0")
	equal(t, (<-reset.queue).Type, "reset")
	b.Close()
	assertClosed(t, reset)
	equal(t, b.subscribe(u, ""), nil)
}

func TestStreamVisibilityAndReplay(t *testing.T) {
	b := NewBroker()
	defer b.Close()
	advisor := User{ID: 1, Role: RoleAdvisor}
	owner := User{ID: 2, Role: RoleOwner}
	a := b.subscribe(advisor, "")
	o := b.subscribe(owner, "")
	for _, topic := range []string{"runs", "admin", "audit", "future_private_topic", "hints"} {
		b.publish(topic, "run-id")
	}
	equal(t, len(a.queue), 2)
	equal(t, len(o.queue), 5)
	reconnect := b.subscribe(advisor, "1")
	equal(t, len(reconnect.queue), 1)
	equal(t, <-reconnect.queue, streamEvent{5, "hints", "run-id"})
	b.RevokeUser(1)
	assertClosed(t, a)
	assertClosed(t, reconnect)
	if !b.active() {
		t.Fatal("disconnected unrelated owner")
	}
	b.unsubscribe(o)
	equal(t, b.active(), false)
}

func TestBrokerConcurrentRevocation(t *testing.T) {
	b := NewBroker()
	var wg sync.WaitGroup
	for i := range 10 {
		wg.Go(func() {
			u := User{ID: int64(i + 1), Role: RoleAdvisor}
			for range 30 {
				c := b.subscribe(u, "")
				b.publish("runs", "run-id")
				b.RevokeUser(u.ID)
				b.unsubscribe(c)
			}
		})
	}
	wg.Wait()
	equal(t, b.active(), false)
	b.Close()
}

func eventResponse(t *testing.T, url string, session Session, last string) *http.Response {
	t.Helper()
	r, err := http.NewRequestWithContext(t.Context(), http.MethodGet, url+"/api/events", nil)
	mustOK(t, err)
	r.AddCookie(&http.Cookie{Name: SessionCookieName, Value: session.Token})
	if last != "" {
		r.Header.Set("Last-Event-ID", last)
	}
	resp, err := (&http.Client{Timeout: 5 * time.Second}).Do(r)
	mustOK(t, err)
	t.Cleanup(func() { resp.Body.Close() })
	return resp
}

func frame(t *testing.T, r *bufio.Reader) string {
	t.Helper()
	var frame strings.Builder
	for {
		line, err := r.ReadString('\n')
		mustOK(t, err)
		if line == "\n" {
			return frame.String()
		}
		frame.WriteString(line)
	}
}

func TestHTTPStreamLogoutReplayAnd429(t *testing.T) {
	x := newExample(t)
	s := writableServer(t, x, openTestDB(t, studioDBPath(t)))
	user := createTestUser(t, s.auth, "reader", RoleAdvisor)
	session := testLogin(t, s.auth, user)
	web := httptest.NewServer(s)
	defer web.Close()
	defer s.broker.Close()
	equal(t, eventResponse(t, web.URL, Session{}, "").StatusCode, 401)
	s.broker.publish("runs", x.id)
	s.broker.publish("audit", "")
	s.broker.publish("annotations", x.id)
	resp := eventResponse(t, web.URL, session, "1")
	equal(t, resp.StatusCode, 200)
	equal(t, resp.Header.Get("Content-Type"), "text/event-stream")
	r := bufio.NewReader(resp.Body)
	equal(t, frame(t, r), ": ready\n")
	equal(t, frame(t, r), "id: 3\ndata: {\"type\":\"annotations\",\"run_id\":\"run-square\"}\n")
	for range 4 {
		equal(t, eventResponse(t, web.URL, session, "").StatusCode, 200)
	}
	equal(t, eventResponse(t, web.URL, session, "").StatusCode, 429)
	mustOK(t, s.auth.Logout(t.Context(), session.Token))
	_, err := r.ReadByte()
	wantErr(t, err, io.EOF)
	equal(t, s.broker.active(), false)
}

func TestHeartbeatAndSessionExpiry(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		ctx, cancel := context.WithCancel(t.Context())
		defer cancel()
		b := NewBroker()
		defer b.Close()
		c := b.subscribe(User{ID: 1, Role: RoleOwner}, "")
		w := httptest.NewRecorder()
		start := time.Now()
		c.stream(w, ctx, func() bool { return time.Since(start) < 21*time.Second })
		equal(t, time.Since(start), 21*time.Second)
		equal(t, heartbeat, 20*time.Second)
		equal(t, w.Body.String(), ": heartbeat\n\n")
	})
}

func TestHTTPStreamAccountRevocation(t *testing.T) {
	x := newExample(t)
	s := writableServer(t, x, openTestDB(t, studioDBPath(t)))
	owner := createTestUser(t, s.auth, "first", RoleOwner)
	other := createTestUser(t, s.auth, "second", RoleOwner)
	web := httptest.NewServer(s)
	defer web.Close()
	defer s.broker.Close()
	advisor, disabled, password := RoleAdvisor, true, testPassword
	for _, patch := range []UserPatch{{Role: &advisor}, {Password: &password}, {Disabled: &disabled}} {
		session := testLogin(t, s.auth, other)
		resp := eventResponse(t, web.URL, session, "")
		r := bufio.NewReader(resp.Body)
		equal(t, frame(t, r), ": ready\n")
		var err error
		other, err = s.auth.UpdateUser(t.Context(), owner.ID, other.ID, patch)
		mustOK(t, err)
		s.broker.publish("runs", "after-revoke")
		rest, err := io.ReadAll(resp.Body)
		_ = resp.Body.Close()
		mustOK(t, err)
		if strings.Contains(string(rest), "after-revoke") {
			t.Fatalf("revoked stream received post-revocation event: %q", rest)
		}
	}
}
