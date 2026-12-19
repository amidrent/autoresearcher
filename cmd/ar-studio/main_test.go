package main

import (
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"encoding/json"
	"encoding/pem"
	"errors"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/studio"
)

func check(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}
func reject(t *testing.T, err error) {
	t.Helper()
	if err == nil {
		t.Fatal("accepted unsafe arguments")
	}
}
func dbPath(t *testing.T) string { return filepath.Join(t.TempDir(), "private", "db.sqlite") }
func invoke(t *testing.T, input string, args ...string) string {
	t.Helper()
	var out bytes.Buffer
	check(t, run(t.Context(), args, strings.NewReader(input), &out))
	return out.String()
}

func TestUserCommandsAndLockout(t *testing.T) {
	db := dbPath(t)
	password := "temporary fixture passphrase"
	invoke(t, password+"\n", "user", "add", "--db", db, "--login", "first", "--role", "owner", "--password-stdin")
	file := filepath.Join(t.TempDir(), "private")
	check(t, os.WriteFile(file, []byte(password+"\r\n"), 0600))
	invoke(t, "", "user", "add", "--db", db, "--login", "second", "--password-file", file)
	invoke(t, "", "user", "passwd", "--db", db, "--login", "first", "--password-file", file)
	invoke(t, "", "user", "disable", "--db", db, "--login", "second")
	err := run(t.Context(), []string{"user", "disable", "--db", db, "--login", "first"}, nil, io.Discard)
	if !errors.Is(err, studio.ErrLastOwner) {
		t.Fatal(err)
	}
	out := invoke(t, "", "user", "list", "--db", db)
	var users []studio.User
	check(t, json.Unmarshal([]byte(out), &users))
	if len(users) != 2 || users[0].Disabled || !users[1].Disabled || users[1].Role != studio.RoleAdvisor {
		t.Fatal(users)
	}
	if strings.Contains(out, password) || strings.Contains(out, "argon2") {
		t.Fatal("credential exposed")
	}
}

func TestNoPasswordArgvOrPermissiveFile(t *testing.T) {
	db := dbPath(t)
	base := []string{"user", "add", "--db", db, "--login", "owner"}
	for _, extra := range [][]string{nil, {"--password", "bad"}, {"--password-stdin", "--password-file", "bad"}, {"--password-stdin"}} {
		reject(t, run(t.Context(), append(base, extra...), strings.NewReader("short"), io.Discard))
	}
	dir := t.TempDir()
	path := filepath.Join(dir, "private")
	link := filepath.Join(dir, "alias")
	check(t, os.WriteFile(path, []byte("fixture passphrase"), 0600))
	check(t, os.Chmod(path, 0644))
	_, err := passwordFile(path)
	reject(t, err)
	check(t, os.Chmod(path, 0600))
	check(t, os.Symlink(path, link))
	_, err = passwordFile(link)
	reject(t, err)
	check(t, os.Link(path, filepath.Join(dir, "copy")))
	_, err = passwordFile(path)
	reject(t, err)
	for _, pw := range []string{"short", strings.Repeat("a", 257), "multiple\npassword lines"} {
		_, err := (userOptions{stdin: true}).password(strings.NewReader(pw))
		reject(t, err)
	}
	if _, err := os.Stat(db); !os.IsNotExist(err) {
		t.Fatal("invalid input created database")
	}
}

func TestServeRejectsUnsafeFlags(t *testing.T) {
	base := []string{"--runs-dir", t.TempDir(), "--db", dbPath(t)}
	for _, flags := range [][]string{
		{"--tls-cert", "certificate"}, {"--tls-key", "key"}, {"--addr", ":18450"}, {"--addr", "0.0.0.0:9000"},
		{"--addr", "[::]:443"}, {"--addr", "nonlocal.example:443"}, {"--addr", "bad"}, {"--runner", "shell"},
		{"--addr", "0.0.0.0:9000", "--tls-cert", "certificate", "--tls-key", "key", "--insecure-dev-cookie"},
	} {
		_, err := parseServe(append(base, flags...))
		reject(t, err)
	}
	for _, key := range []string{"INVOCATION_ID", "NOTIFY_SOCKET", "JOURNAL_STREAM", "SYSTEMD_EXEC_PID", "LISTEN_PID", "LISTEN_FDS"} {
		t.Run(key, func(t *testing.T) {
			t.Setenv(key, "test")
			_, err := parseServe(append(base, "--insecure-dev-cookie"))
			reject(t, err)
		})
	}
	for _, args := range [][]string{nil, {"unknown"}, {"user"}, {"user", "unknown"}, {"user", "disable", "--db", "db"}, {"serve", "--db", "db"}} {
		reject(t, run(t.Context(), args, nil, io.Discard))
	}
}

func TestReadonlyCannotCreateDatabaseInsideRuns(t *testing.T) {
	runs := t.TempDir()
	inside := filepath.Join(runs, "state", "db.sqlite")
	args := []string{"serve", "--runs-dir", runs, "--db", inside, "--read-only-runs"}
	reject(t, run(t.Context(), args, nil, io.Discard))
	if _, err := os.Stat(filepath.Dir(inside)); !os.IsNotExist(err) {
		t.Fatal("read-only collection modified")
	}
	_, err := parseServe([]string{"--runs-dir", runs, "--db", dbPath(t), "--telemetry-db", inside})
	reject(t, err)
}

func TestServeDefaults(t *testing.T) {
	base := []string{"--runs-dir", t.TempDir(), "--db", dbPath(t)}
	for _, test := range []struct {
		args     []string
		mode     string
		readonly bool
	}{
		{nil, "readonly", true}, {[]string{"--runner", "readonly", "--read-only-runs=false"}, "readonly", true},
		{[]string{"--allow-hint-writes"}, "readonly", false}, {[]string{"--allow-hint-writes", "--read-only-runs"}, "readonly", true},
		{[]string{"--runner", "local", "--addr", "[::1]:9000"}, "local", false}, {[]string{"--runner", "herdr", "--addr", "localhost:0"}, "active", false},
		{[]string{"--runner", "local", "--addr", "0.0.0.0:443", "--tls-cert", "cert", "--tls-key", "key", "--read-only-runs"}, "local", true},
	} {
		o, err := parseServe(append(base, test.args...))
		check(t, err)
		if o.cfg.ReadOnlyRuns != test.readonly || o.cfg.Runner.Capabilities().Mode != test.mode {
			t.Fatal(test.mode)
		}
		o.cfg.Runner.Close()
	}
}

func testTLS(t *testing.T) ([]string, *http.Client) {
	t.Helper()
	fixture := httptest.NewTLSServer(http.NotFoundHandler())
	defer fixture.Close()
	pair := fixture.TLS.Certificates[0]
	cert := filepath.Join(t.TempDir(), "cert.pem")
	key := filepath.Join(t.TempDir(), "key.pem")
	der, err := x509.MarshalPKCS8PrivateKey(pair.PrivateKey)
	check(t, err)
	check(t, os.WriteFile(cert, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: pair.Certificate[0]}), 0600))
	check(t, os.WriteFile(key, pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: der}), 0600))
	pool := x509.NewCertPool()
	pool.AddCert(fixture.Certificate())
	client := &http.Client{Timeout: 3 * time.Second, Transport: &http.Transport{TLSClientConfig: &tls.Config{RootCAs: pool, MinVersion: tls.VersionTLS12}}}
	return []string{"--tls-cert", cert, "--tls-key", key}, client
}

func TestServeLoopbackHealthAndShutdown(t *testing.T) {
	for _, scheme := range []string{"http", "https"} {
		t.Run(scheme, func(t *testing.T) {
			probe, err := net.Listen("tcp", "127.0.0.1:0")
			check(t, err)
			addr := probe.Addr().String()
			check(t, probe.Close())
			args := []string{"serve", "--runs-dir", t.TempDir(), "--db", dbPath(t), "--addr", addr}
			client := &http.Client{Timeout: 3 * time.Second}
			if scheme == "https" {
				flags, c := testTLS(t)
				client = c
				args = append(args, flags...)
			}
			ctx, cancel := context.WithCancel(t.Context())
			defer cancel()
			done := make(chan error, 1)
			go func() { done <- run(ctx, args, nil, io.Discard) }()
			resp := awaitHealth(t, client, scheme+"://"+addr+"/api/health")
			resp.Body.Close()
			if resp.StatusCode != 200 || (resp.Header.Get("Strict-Transport-Security") != "") != (scheme == "https") {
				t.Fatal(resp.Status)
			}
			cancel()
			check(t, <-done)
		})
	}
}

func awaitHealth(t *testing.T, c *http.Client, url string) *http.Response {
	t.Helper()
	deadline := time.Now().Add(5 * time.Second)
	for {
		resp, err := c.Get(url)
		if err == nil {
			return resp
		}
		if time.Now().After(deadline) {
			t.Fatal(err)
		}
		time.Sleep(10 * time.Millisecond)
	}
}
