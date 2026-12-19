// Command ar-studio serves the authenticated Research Studio or administers
// its local accounts. Passwords are never command-line values.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/netip"
	"os"
	"os/signal"
	"path/filepath"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/studio"
)

var errUsage = errors.New("usage: ar-studio serve --runs-dir DIR --db FILE [options] | user add|passwd|list|disable --db FILE [--login NAME] [--role owner|advisor] [--password-stdin | --password-file FILE]")

func main() {
	ctx, cancel := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer cancel()
	if err := run(ctx, os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(ctx context.Context, args []string, in io.Reader, out io.Writer) error {
	if len(args) == 0 {
		return errUsage
	}
	switch args[0] {
	case "serve":
		options, err := parseServe(args[1:])
		if err != nil {
			return err
		}
		return options.serve(ctx)
	case "user":
		return users(ctx, args[1:], in, out)
	default:
		return errUsage
	}
}

type serveOptions struct {
	cfg                         studio.ServerConfig
	commands                    studio.RunnerConfig
	addr, db, cert, key, runner string
}

func parseServe(args []string) (serveOptions, error) {
	var o serveOptions
	f := flag.NewFlagSet("serve", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	f.StringVar(&o.cfg.RunsDir, "runs-dir", "", "run collection")
	f.StringVar(&o.db, "db", "", "private SQLite database")
	f.StringVar(&o.addr, "addr", "127.0.0.1:18450", "HTTP(S) listen address")
	f.StringVar(&o.cert, "tls-cert", "", "certificate chain")
	f.StringVar(&o.key, "tls-key", "", "TLS server key")
	f.StringVar(&o.runner, "runner", "readonly", "readonly, local or herdr")
	f.BoolVar(&o.cfg.ReadOnlyRuns, "read-only-runs", false, "disable all run writes")
	f.BoolVar(&o.cfg.AllowHintWrites, "allow-hint-writes", false, "allow hints with readonly adapter")
	f.BoolVar(&o.cfg.InsecureDevCookie, "insecure-dev-cookie", false, "loopback development only")
	f.BoolVar(&o.cfg.TrustProxyLoopback, "trust-proxy-loopback", false, "trust immediate loopback proxy hop")
	f.StringVar(&o.commands.ARBin, "ar-bin", "autoresearcher", "pipeline executable")
	f.StringVar(&o.commands.ClearancePolicy, "clearance-policy", "", "trusted clearance policy")
	f.StringVar(&o.commands.LeanRoot, "lean-root", "", "Lean installation")
	f.StringVar(&o.commands.TelemetryDB, "telemetry-db", "", "proof guard ledger")
	f.StringVar(&o.commands.PaperCommand, "paper-cmd", "", "local paper builder executable")
	if f.Parse(args) != nil || f.NArg() != 0 || o.db == "" || o.cfg.RunsDir == "" {
		return o, errUsage
	}
	if err := o.validate(); err != nil {
		return o, err
	}
	o.cfg.ClearancePolicy = o.commands.ClearancePolicy
	switch o.runner {
	case "readonly":
		o.cfg.Runner = studio.ReadOnlyAdapter{}
		o.cfg.ReadOnlyRuns = o.cfg.ReadOnlyRuns || !o.cfg.AllowHintWrites
	case "local":
		o.cfg.Runner = studio.NewLocalCLIAdapter(o.commands)
	case "herdr":
		o.cfg.Runner = studio.NewHerdrAdapter(o.commands)
	default:
		return o, errUsage
	}
	return o, nil
}

func underSystemd() bool {
	for _, key := range []string{"INVOCATION_ID", "NOTIFY_SOCKET", "JOURNAL_STREAM", "SYSTEMD_EXEC_PID", "LISTEN_PID", "LISTEN_FDS"} {
		if _, present := os.LookupEnv(key); present {
			return true
		}
	}
	cgroup, err := os.ReadFile("/proc/self/cgroup")
	return err != nil || strings.Contains(string(cgroup), ".service")
}

func (o *serveOptions) validate() error {
	host, port, err := net.SplitHostPort(o.addr)
	if err != nil || port == "" {
		return errUsage
	}
	if host == "localhost" {
		host = "127.0.0.1"
		o.addr = net.JoinHostPort(host, port)
	}
	addr, _ := netip.ParseAddr(host)
	loopback := addr.Unmap().IsLoopback()
	if (o.cert == "") != (o.key == "") {
		return errors.New("both TLS certificate and key are required")
	}
	if !loopback && o.cert == "" {
		return errors.New("non-loopback binding requires TLS")
	}
	if o.cfg.InsecureDevCookie && (!loopback || underSystemd()) {
		return errors.New("insecure cookies require a non-service loopback session")
	}
	return o.validateStatePaths()
}

// Opening SQLite creates files even with the readonly adapter. Never let
// state or a telemetry sidecar become part of a scientific run collection.
func (o serveOptions) validateStatePaths() error {
	runs, err := filepath.Abs(o.cfg.RunsDir)
	if err != nil {
		return err
	}
	for _, file := range []string{o.db, o.commands.TelemetryDB} {
		if file == "" {
			continue
		}
		abs, err := filepath.Abs(file)
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(runs, abs)
		if err != nil || filepath.IsLocal(rel) {
			return errors.New("database paths must be outside runs")
		}
	}
	return nil
}

func (o serveOptions) serve(ctx context.Context) error {
	db, err := studio.OpenDB(o.db)
	if err != nil {
		return err
	}
	defer db.Close()
	o.cfg.DB = db
	server, err := studio.NewServer(o.cfg)
	if err != nil {
		return err
	}
	defer server.Close()
	h := server.HTTPServer(o.addr)
	listener, err := net.Listen("tcp", o.addr)
	if err != nil {
		return err
	}
	defer listener.Close()
	done := make(chan struct{})
	stop := context.AfterFunc(ctx, func() {
		defer close(done)
		grace, cancel := context.WithTimeout(context.Background(), 20*time.Second)
		defer cancel()
		if h.Shutdown(grace) != nil {
			_ = h.Close()
		}
	})
	if o.cert != "" {
		err = h.ServeTLS(listener, o.cert, o.key)
	} else {
		err = h.Serve(listener)
	}
	if !stop() {
		<-done
	}
	if errors.Is(err, http.ErrServerClosed) {
		return nil
	}
	return err
}

type userOptions struct {
	command, db, login, role, file string
	stdin                          bool
}

func parseUser(args []string) (userOptions, error) {
	var o userOptions
	if len(args) == 0 {
		return o, errUsage
	}
	o.command = args[0]
	f := flag.NewFlagSet(o.command, flag.ContinueOnError)
	f.SetOutput(io.Discard)
	f.StringVar(&o.db, "db", "", "private SQLite database")
	if o.command != "list" {
		f.StringVar(&o.login, "login", "", "account login")
	}
	if o.command == "add" {
		f.StringVar(&o.role, "role", "advisor", "owner or advisor")
	}
	switch o.command {
	case "add", "passwd":
		f.BoolVar(&o.stdin, "password-stdin", false, "read one password from stdin")
		f.StringVar(&o.file, "password-file", "", "private 0600 password file")
	case "list", "disable":
	default:
		return o, errUsage
	}
	if f.Parse(args[1:]) != nil || o.db == "" || f.NArg() != 0 {
		return o, errUsage
	}
	if !o.hasLogin() {
		return o, errUsage
	}
	return o, nil
}

func (o userOptions) hasLogin() bool { return o.command == "list" || o.login != "" }

func passwordFile(path string) (*os.File, error) {
	abs, err := filepath.Abs(path)
	if err != nil {
		return nil, errUsage
	}
	real, err := filepath.EvalSymlinks(abs)
	if err != nil || real != abs {
		return nil, errUsage
	}
	before, err := os.Lstat(abs)
	if err != nil || before.Mode() != 0600 {
		return nil, errUsage
	}
	f, err := os.OpenFile(abs, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, errUsage
	}
	if !samePasswordFile(f, before) {
		f.Close()
		return nil, errUsage
	}
	return f, nil
}

func samePasswordFile(f *os.File, before os.FileInfo) bool {
	after, err := f.Stat()
	if err != nil || !os.SameFile(before, after) || after.Mode() != 0600 {
		return false
	}
	st, ok := after.Sys().(*syscall.Stat_t)
	return ok && st.Nlink == 1 && int(st.Uid) == os.Geteuid()
}

func (o userOptions) password(in io.Reader) (string, error) {
	if o.stdin == (o.file != "") {
		return "", errUsage
	}
	if !o.stdin {
		f, err := passwordFile(o.file)
		if err != nil {
			return "", err
		}
		defer f.Close()
		in = f
	}
	b, err := io.ReadAll(io.LimitReader(in, 259))
	if err != nil {
		return "", errUsage
	}
	password := strings.TrimSuffix(strings.TrimSuffix(string(b), "\n"), "\r")
	if strings.ContainsAny(password, "\r\n") || len(password) < 12 || len(password) > 256 {
		return "", studio.ErrPasswordLength
	}
	return password, nil
}

func users(ctx context.Context, args []string, in io.Reader, out io.Writer) error {
	o, err := parseUser(args)
	if err != nil {
		return err
	}
	var password string
	if o.command == "add" || o.command == "passwd" {
		password, err = o.password(in)
		if err != nil {
			return err
		}
	}
	db, err := studio.OpenDB(o.db)
	if err != nil {
		return err
	}
	defer db.Close()
	if o.command == "list" {
		list, err := db.Users(ctx)
		if err != nil {
			return err
		}
		return json.NewEncoder(out).Encode(list)
	}
	return o.update(ctx, db, password)
}

func (o userOptions) update(ctx context.Context, db *studio.DB, password string) error {
	a := studio.NewAuth(db, studio.AuthOptions{})
	if o.command == "add" {
		_, err := a.CreateUser(ctx, 0, studio.NewUser{Login: o.login, Password: password, Role: studio.Role(o.role)})
		return err
	}
	user, err := db.UserByLogin(ctx, o.login)
	if err != nil {
		return err
	}
	patch := studio.UserPatch{Password: &password}
	if o.command == "disable" {
		disabled := true
		patch = studio.UserPatch{Disabled: &disabled}
	}
	_, err = a.UpdateUser(ctx, 0, user.ID, patch)
	return err
}
