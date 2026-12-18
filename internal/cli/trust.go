package cli

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"encoding/base64"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/tracks"
)

const (
	policyFile      = "clearance-policy.json"
	runnerFile      = "ar-redteam-runner.py"
	pcRunnerFile    = "ar-pc-runner.py"
	proofRunnerFile = "ar-proof-runner.py"
	lspRunnerFile   = "ar-lean-lsp-bwrap.py"
)

const neonReadOnly = `---
name: pi-neon-ro
description: Interactive read-only Gemini 4 Neon reviewer
command: /usr/local/bin/pi --provider google-ai-ultra --model gemini-4-neon --thinking high --tools read,grep,find,ls --no-mcp --no-extensions --no-session --no-context-files --no-skills --no-approve
---
You are an independent read-only reviewer. Inspect only the assigned evidence. Do not delegate.
`

var reviewRoutes = [...]struct{ family, template, model string }{
	{"google", "pi-neon-ro", "gemini-4-neon"},
	{"openai", "codex-astra-ro", "gpt-6.3-astra"},
	{"anthropic", "devin-opus-ro", "claude-opus-5-5-high"},
}

type trustConfig struct {
	dir, templates, space, hc, bwrap string
	leanRoot                         string
	scripts                          map[string][]byte
	force                            bool
}

func cmdTrustInit(ctx context.Context, args []string, cfg runConfig) (int, error) {
	var c trustConfig
	fs := flag.NewFlagSet("trust-init", flag.ContinueOnError)
	fs.SetOutput(cfg.stderr)
	fs.StringVar(&c.dir, "dir", "", "external trust root (required)")
	fs.StringVar(&c.templates, "templates-dir", "", "Herdr templates (default ~/.config/herdr-core/templates)")
	fs.StringVar(&c.space, "hc-space-bin", "", "absolute hc-space path")
	fs.StringVar(&c.hc, "hc-bin", "", "absolute hc path")
	fs.StringVar(&c.bwrap, "bwrap-bin", "", "absolute bwrap path")
	fs.StringVar(&c.leanRoot, "lean-root", "", "pinned Lean project for offline indexing (default: verification/lean when provisioned)")
	fs.BoolVar(&c.force, "force", false, "rotate all five signing keys and replace the policy")
	if err := validateFlagArgs(fs, args); err != nil {
		return 2, err
	}
	if err := fs.Parse(args); err != nil {
		return 2, nil
	}
	if fs.NArg() != 0 || c.dir == "" {
		return 2, errors.New("trust-init requires --dir and no positional arguments")
	}
	if err := c.resolve(); err != nil {
		return 2, err
	}
	if err := c.install(ctx); err != nil {
		return 2, err
	}
	fmt.Fprintln(cfg.stdout, "Initialized external trust policy, review and proof runners")
	if c.leanRoot == "" {
		fmt.Fprintln(cfg.stdout, "Mathlib not provisioned; offline indexing deferred")
	}
	return 0, nil
}

func (c *trustConfig) resolve() error {
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		return err
	}
	repo, err = filepath.EvalSymlinks(repo)
	if err != nil {
		return err
	}
	c.scripts = make(map[string][]byte)
	for _, name := range []string{runnerFile, pcRunnerFile, proofRunnerFile, lspRunnerFile} {
		if c.scripts[name], err = readRunner(repo, name); err != nil {
			return err
		}
	}
	if c.leanRoot == "" {
		lean := filepath.Join(repo, "verification", "lean")
		if _, err := os.Lstat(filepath.Join(lean, ".lake/packages/mathlib")); !errors.Is(err, os.ErrNotExist) {
			c.leanRoot = lean // Present but invalid pins must fail installation.
		}
	} else if c.leanRoot, err = filepath.Abs(c.leanRoot); err != nil {
		return err
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return err
	}
	if c.templates == "" {
		c.templates = filepath.Join(home, ".config", "herdr-core", "templates")
	}
	for _, path := range []*string{&c.dir, &c.templates} {
		if *path, err = resolveExternalDir(repo, *path); err != nil {
			return err
		}
	}
	for name, bin := range map[string]*string{"hc-space": &c.space, "hc": &c.hc, "bwrap": &c.bwrap} {
		if *bin, err = resolveBinary(home, name, *bin); err != nil {
			return err
		}
	}
	return nil
}

func readRunner(repo, name string) ([]byte, error) {
	path := filepath.Join(repo, "scripts", name)
	if real, err := filepath.EvalSymlinks(path); err != nil || real != path {
		return nil, errors.New("unsafe or missing repository review runner")
	}
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	if st, err := f.Stat(); err != nil || !st.Mode().IsRegular() {
		return nil, errors.New("invalid repository review runner")
	}
	return readBounded(f, 1<<20)
}

func resolveExternalDir(repo, path string) (string, error) {
	abs, err := filepath.Abs(path)
	if err != nil {
		return "", err
	}
	rel, err := filepath.Rel(repo, abs)
	if err != nil || filepath.IsLocal(rel) {
		return "", errors.New("trust directories must be outside the workspace")
	}
	// Resolve the existing prefix before making any changes. A symlink with
	// a missing suffix must not let MkdirAll create a tree in the checkout.
	prefix := abs
	for {
		if _, err := os.Lstat(prefix); !errors.Is(err, os.ErrNotExist) {
			break
		}
		prefix = filepath.Dir(prefix)
	}
	if real, err := filepath.EvalSymlinks(prefix); err != nil || real != prefix {
		return "", errors.New("unsafe trust directory path")
	}
	return abs, nil
}

func resolveBinary(home, name, bin string) (string, error) {
	if bin == "" {
		var err error
		bin, err = exec.LookPath(name)
		if err != nil {
			bin = filepath.Join(home, ".local", "bin", name)
		}
	}
	st, err := os.Stat(bin)
	if _, lookupErr := exec.LookPath(bin); err != nil || !st.Mode().IsRegular() || lookupErr != nil || !filepath.IsAbs(bin) {
		return "", fmt.Errorf("absolute executable --%s-bin required", name)
	}
	return bin, nil
}

func trustDirectory(path string, private bool) (*os.Root, error) {
	if err := os.MkdirAll(path, 0700); err != nil {
		return nil, err
	}
	d, err := os.OpenRoot(path)
	if err != nil {
		return nil, err
	}
	lst, err := os.Lstat(path)
	real, resolveErr := filepath.EvalSymlinks(path)
	if err != nil || resolveErr != nil || real != path || !safeTrustDirectory(d, lst, private) {
		d.Close()
		return nil, errors.New("unsafe trust directory identity or permissions")
	}
	return d, nil
}

func safeTrustDirectory(d *os.Root, lst os.FileInfo, private bool) bool {
	st, err := d.Stat(".")
	if err != nil || !os.SameFile(st, lst) || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
		return false
	}
	if private {
		return st.Mode() == os.ModeDir|0700
	}
	return st.Mode().Perm()&0002 == 0
}

// Child creation, opening and identity checks stay relative to the locked fd.
func trustChild(d *os.Root, name string, create bool) (*os.Root, error) {
	if create {
		if err := d.Mkdir(name, 0700); err != nil && !errors.Is(err, os.ErrExist) {
			return nil, err
		}
	}
	child, err := d.OpenRoot(name)
	if err != nil {
		return nil, err
	}
	lst, err := d.Lstat(name)
	if err != nil || !safeTrustDirectory(child, lst, true) {
		child.Close()
		return nil, errors.New("unsafe trust subdirectory")
	}
	return child, nil
}

func (c trustConfig) install(ctx context.Context) error {
	d, err := trustDirectory(c.dir, true)
	if err != nil {
		return err
	}
	defer d.Close()
	lock, err := d.Open(".")
	if err != nil {
		return err
	}
	defer lock.Close()
	if err := syscall.Flock(int(lock.Fd()), syscall.LOCK_EX|syscall.LOCK_NB); err != nil {
		return errors.New("cannot lock trust root")
	}
	_, policyErr := d.Lstat(policyFile)
	reuse := !c.force && !errors.Is(policyErr, os.ErrNotExist)
	keys, err := trustChild(d, "keys", !reuse)
	if err != nil {
		return err
	}
	defer keys.Close()
	// Reject invalid material before creating runners or indexing Mathlib.
	// Recheck at install time in case it changed during the build.
	if reuse {
		if err := checkExistingKeys(d, keys, trustRoles()); err != nil {
			return err
		}
	}
	runners, err := trustChild(d, "runners", true)
	if err != nil {
		return err
	}
	defer runners.Close()
	templates, err := trustDirectory(c.templates, false)
	if err != nil {
		return err
	}
	defer templates.Close()
	if c.leanRoot != "" {
		if _, err := proof.BuildLocalLoogle(ctx, c.dir, c.leanRoot); err != nil {
			return fmt.Errorf("index pinned Mathlib: %w", err)
		}
	}
	if err := installPolicy(d, keys, c.force); err != nil {
		return err
	}
	if err := installFile(templates, "pi-neon-ro.md", []byte(neonReadOnly), 0600); err != nil {
		return err
	}
	return c.installRunners(runners)
}

func (c trustConfig) installRunners(runners *os.Root) error {
	// The checkout is an installation input, never a runtime import path.
	for _, name := range []string{runnerFile, pcRunnerFile, proofRunnerFile, lspRunnerFile} {
		if err := installFile(runners, name, c.scripts[name], 0600); err != nil {
			return err
		}
	}
	for _, route := range reviewRoutes {
		shim := func(name, script string, extra ...string) error {
			args := append([]string{filepath.Join(runners.Name(), script), "--trust-dir", c.dir,
				"--hc-space-bin", c.space, "--hc-bin", c.hc, "--bwrap-bin", c.bwrap,
				"--family", route.family, "--model", route.model}, extra...)
			for i, arg := range args {
				args[i] = "'" + strings.ReplaceAll(arg, "'", `'"'"'`) + "'"
			}
			body := "#!/bin/sh\nexec python3 -I -B " + strings.Join(args, " ") + "\n"
			return installFile(runners, name, []byte(body), 0700)
		}
		if err := shim("redteam-"+route.family, runnerFile, "--templates-dir", c.templates, "--template", route.template); err != nil {
			return err
		}
		if route.family == "openai" || route.family == "google" {
			for _, role := range []string{"strategist", "formalizer", "simplify-finder", "simplify-editor"} {
				if err := shim("proof-"+role+"-"+route.family, proofRunnerFile, "--role", role); err != nil {
					return err
				}
			}
		}
		for _, role := range []string{"router", "formalist", "a_star", "editor", "drafter"} {
			if err := shim("pc-"+role+"-"+route.family, pcRunnerFile, "--role", role); err != nil {
				return err
			}
		}
	}
	return nil
}

// Publish by rename, never by opening an existing path for writing. Even an
// interrupted rotation leaves no truncated file that a signer could consume.
func installFile(dir *os.Root, name string, data []byte, mode os.FileMode) error {
	tmp := ".init-" + rand.Text()
	f, err := dir.OpenFile(tmp, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	defer dir.Remove(tmp)
	_, err = f.Write(data)
	if err = errors.Join(err, f.Chmod(mode), f.Close()); err != nil {
		return err
	}
	return dir.Rename(tmp, name)
}

func trustPolicy(pubs map[string][]byte) novelty.Policy {
	p := novelty.Policy{
		SchemaVersion: 2, OwnerPub: pubs["owner"], SweepPub: pubs["sweep"],
		RedTeamPubs: map[string][]byte{}, MaxTTLHours: 24, Skew: 300,
		RequireAlphaXiv: true, RequireSemanticScholar: true, RequireOpenAlexKey: true, RequireCrossref: true,
		AllowedRedTeamFamilies: []string{"google", "openai"}, AllowPrivate: true,
		ModelFamilyMap: map[string]string{
			"gpt-6.3-astra-persistent": "openai", "openai/gpt-6.3-astra-persistent": "openai",
			"google-ai-ultra/gemini-4-neon": "google", "claude-opus-5.5": "anthropic",
		},
	}
	for _, route := range reviewRoutes {
		p.RedTeamPubs[route.family] = pubs["redteam-"+route.family]
		p.ModelFamilyMap[route.model] = route.family
		p.ModelFamilyMap[route.family+"/"+route.model] = route.family
	}
	return p
}

func trustRoles() []string {
	roles := []string{"owner", "sweep"}
	for _, route := range reviewRoutes {
		roles = append(roles, "redteam-"+route.family)
	}
	return roles
}

func installPolicy(d, keys *os.Root, force bool) error {
	roles := trustRoles()
	if !force {
		if _, err := d.Lstat(policyFile); !errors.Is(err, os.ErrNotExist) {
			return checkExistingKeys(d, keys, roles)
		}
		for _, role := range roles {
			if _, err := keys.Lstat(role + ".ed25519"); !errors.Is(err, os.ErrNotExist) {
				return errors.New("incomplete trust material; use --force to rotate")
			}
		}
	}
	return generatePolicy(d, keys, roles)
}

func generatePolicy(d, keys *os.Root, roles []string) error {
	pubs := make(map[string][]byte)
	for _, role := range roles {
		pub, key, err := ed25519.GenerateKey(rand.Reader)
		if err != nil {
			return err
		}
		pubs[role] = pub
		if err := installFile(keys, role+".ed25519", []byte(base64.StdEncoding.EncodeToString(key)+"\n"), 0600); err != nil {
			return err
		}
	}
	data, err := novelty.Canonical(trustPolicy(pubs))
	if err != nil {
		return err
	}
	if err := installFile(d, policyFile, data, 0600); err != nil {
		return err
	}
	return checkExistingKeys(d, keys, roles)
}

func checkExistingKeys(d, keys *os.Root, roles []string) error {
	invalid := errors.New("invalid or incomplete trust material; use --force to rotate")
	raw, err := readPrivateAt(d, policyFile, 1<<20)
	var pinned novelty.Policy
	if err != nil || novelty.Decode(raw, &pinned) != nil {
		return invalid
	}
	// LoadPolicy checks externality and independent Ed25519 keys. Its path
	// lookup must validate the very same policy as the locked directory fd.
	policy, err := novelty.LoadPolicy(filepath.Join(d.Name(), policyFile))
	if err != nil || policy.Digest() != pinned.Digest() {
		return invalid
	}
	files, err := keys.Open(".")
	if err != nil {
		return invalid
	}
	defer files.Close()
	if entries, err := files.ReadDir(-1); err != nil || len(entries) != len(roles) {
		return invalid
	}
	pubs := make(map[string][]byte)
	for _, role := range roles {
		pubs[role], err = trustedPublicKey(keys, role+".ed25519")
		if err != nil {
			return invalid
		}
	}
	if policy.Digest() != trustPolicy(pubs).Digest() {
		return invalid
	}
	return nil
}

func readBounded(f *os.File, limit int64) ([]byte, error) {
	raw, err := io.ReadAll(io.LimitReader(f, limit+1))
	if err != nil || len(raw) == 0 || int64(len(raw)) > limit {
		return nil, errors.New("empty, oversized or unreadable trust file")
	}
	return raw, nil
}

func readPrivateAt(d *os.Root, name string, limit int64) ([]byte, error) {
	f, err := d.OpenFile(name, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil || st.Mode() != 0600 || st.Sys().(*syscall.Stat_t).Nlink != 1 || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
		return nil, errors.New("unsafe trust file")
	}
	return readBounded(f, limit)
}

func trustedPublicKey(keys *os.Root, name string) ([]byte, error) {
	raw, err := readPrivateAt(keys, name, 512)
	if err != nil {
		return nil, err
	}
	defer clear(raw)
	key, err := base64.StdEncoding.Strict().DecodeString(string(raw))
	if err != nil || len(key) != ed25519.PrivateKeySize || base64.StdEncoding.EncodeToString(key)+"\n" != string(raw) || !bytes.Equal(key, ed25519.NewKeyFromSeed(key[:ed25519.SeedSize])) {
		return nil, errors.New("invalid signing key")
	}
	return key[ed25519.SeedSize:], nil
}
