package studio

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"strconv"
	"sync"
	"time"
)

const (
	streamLimit = 64
	userLimit   = 5
	heartbeat   = 20 * time.Second
)

// An invalidation is intentionally not a serialized audit row or artifact.
// Clients refetch through the same authentication and integrity gates.
type streamEvent struct {
	id    uint64
	Type  string `json:"type"`
	RunID string `json:"run_id,omitempty"`
}

func (e streamEvent) visible(user User) bool {
	switch e.Type {
	case "runs", "hints", "annotations", "verdicts", "proposals", "reset":
		return user.Role.valid()
	default:
		return user.enabledOwner()
	}
}

type subscription struct {
	user  User
	queue chan streamEvent
	done  chan struct{}
}

type Broker struct {
	mu      sync.Mutex
	clients map[*subscription]bool
	seq     uint64
	history []streamEvent
	closed  bool
}

func NewBroker() *Broker { return &Broker{clients: map[*subscription]bool{}} }

func (b *Broker) dropLocked(c *subscription) {
	if b.clients[c] {
		delete(b.clients, c)
		close(c.done)
	}
}

func (b *Broker) unsubscribe(c *subscription) {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.dropLocked(c)
}

func (b *Broker) RevokeUser(uid int64) {
	b.mu.Lock()
	defer b.mu.Unlock()
	for c := range b.clients {
		if c.user.ID == uid {
			b.dropLocked(c)
		}
	}
}

func (b *Broker) Close() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.closed = true
	for c := range b.clients {
		b.dropLocked(c)
	}
}

func (b *Broker) active() bool {
	b.mu.Lock()
	defer b.mu.Unlock()
	return len(b.clients) > 0
}

func (b *Broker) publish(topic, id string) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.closed {
		return
	}
	b.seq++
	e := streamEvent{b.seq, topic, id}
	b.history = append(b.history, e)
	if len(b.history) > streamLimit {
		b.history = b.history[1:]
	}
	for c := range b.clients {
		if !e.visible(c.user) {
			continue
		}
		select {
		case c.queue <- e:
		default:
			b.dropLocked(c)
		}
	}
}

func (b *Broker) replay(c *subscription, last uint64) {
	if last > b.seq || b.seq-last > streamLimit {
		c.queue <- streamEvent{id: b.seq, Type: "reset"}
		return
	}
	for _, e := range b.history {
		if e.id > last && e.visible(c.user) {
			c.queue <- e
		}
	}
}

func (b *Broker) subscribe(user User, last string) *subscription {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.closed || len(b.clients) >= streamLimit {
		return nil
	}
	n := 0
	for c := range b.clients {
		if c.user.ID == user.ID {
			n++
		}
	}
	if n >= userLimit {
		return nil
	}
	c := &subscription{user, make(chan streamEvent, streamLimit), make(chan struct{})}
	if last != "" {
		seq, _ := strconv.ParseUint(last, 10, 64)
		b.replay(c, seq)
	}
	b.clients[c] = true
	return c
}

func (a *Auth) activeSession(ctx context.Context, s Session) bool {
	hash := tokenHash(s.Token)
	now := a.now()
	var active bool
	err := a.db.sql.QueryRowContext(ctx, `SELECT EXISTS(SELECT 1 FROM sessions s JOIN users u ON u.id=s.user_id
	 WHERE s.token_hash=? AND u.id=? AND u.role=? AND NOT u.disabled AND s.created_at>? AND s.last_seen>?)`,
		hash[:], s.User.ID, s.User.Role, now.Add(-absoluteTTL).UnixMilli(), now.Add(-idleTTL).UnixMilli()).Scan(&active)
	return err == nil && active
}

func sendFrame(w http.ResponseWriter, frame string) bool {
	control := http.NewResponseController(w)
	_ = control.SetWriteDeadline(time.Now().Add(5 * time.Second))
	defer control.SetWriteDeadline(time.Time{})
	if _, err := fmt.Fprint(w, frame); err != nil {
		return false
	}
	return control.Flush() == nil
}

func (e streamEvent) send(w http.ResponseWriter, valid func() bool) bool {
	data, _ := json.Marshal(e)
	return valid() && sendFrame(w, fmt.Sprintf("id: %d\ndata: %s\n\n", e.id, data))
}

func (c *subscription) stream(w http.ResponseWriter, ctx context.Context, valid func() bool) {
	ping := time.NewTicker(heartbeat)
	defer ping.Stop()
	// Separate CLI processes cannot call this process's notifier. Detect their
	// revocations too, without refreshing a session's idle clock.
	check := time.NewTicker(time.Second)
	defer check.Stop()
	for {
		select {
		case <-ctx.Done():
			return
		case <-c.done:
			return
		case <-check.C:
			if !valid() {
				return
			}
		case <-ping.C:
			if !sendFrame(w, ": heartbeat\n\n") {
				return
			}
		case e := <-c.queue:
			if !e.send(w, valid) {
				return
			}
		}
	}
}

func (b *Broker) serve(w http.ResponseWriter, r *http.Request, a *Auth) {
	s, ok := RequestSession(r)
	if !ok {
		WriteAuthError(w, ErrUnauthenticated)
		return
	}
	c := b.subscribe(s.User, r.Header.Get("Last-Event-ID"))
	if c == nil {
		authError(w, http.StatusTooManyRequests, "stream_limit")
		return
	}
	defer b.unsubscribe(c)
	valid := func() bool {
		select {
		case <-c.done:
			return false
		default:
			return a.activeSession(r.Context(), s)
		}
	}
	// Close the auth -> subscription race: a revocation before insertion
	// missed the notifier, one after insertion will close c.done.
	if !valid() {
		WriteAuthError(w, ErrUnauthenticated)
		return
	}
	w.Header().Set("Content-Type", "text/event-stream")
	w.Header().Set("Cache-Control", "no-store")
	w.Header().Set("X-Accel-Buffering", "no")
	if sendFrame(w, ": ready\n\n") {
		c.stream(w, r.Context(), valid)
	}
}
