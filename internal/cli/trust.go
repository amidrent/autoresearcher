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
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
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

var reviewRoutes = [...]struct{ family, model string }{
	{"google", "gemini-4-neon"},
	{"openai", "gpt-6.3-astra"},
	{"anthropic", "claude-opus-5-5-high"},
	{"deepseek", "deepseek-v4.1-flash"},
}

type trustConfig struct {
	dir, space, hc, bwrap string
	leanRoot              string
	scripts               map[string][]byte
	force, upgrade        bool
	imports               []string
}

func cmdTrustInit(ctx context.Context, args []string, cfg runConfig) (int, error) {
	var c trustConfig
	fs := flag.NewFlagSet("trust-init", flag.ContinueOnError)
	fs.SetOutput(cfg.stderr)
	fs.StringVar(&c.dir, "dir", "", "external trust root (required)")
	fs.String("templates-dir", "", "deprecated; ignored (runners pin their own commands)")
	fs.StringVar(&c.space, "hc-space-bin", "", "absolute hc-space path")
	fs.StringVar(&c.hc, "hc-bin", "", "absolute hc path")
	fs.StringVar(&c.bwrap, "bwrap-bin", "", "absolute bwrap path")
	fs.StringVar(&c.leanRoot, "lean-root", "", "pinned Lean project for offline indexing (default: verification/lean when provisioned)")
	fs.BoolVar(&c.force, "force", false, "rotate all six signing keys and replace the policy")
	fs.BoolVar(&c.upgrade, "upgrade-additive", false, "upgrade v2 without rotating existing keys, or resume an upgrade")
	fs.Func("import-prior-policy", "external v2 policy to preserve for archival replay (repeatable)", func(path string) error {
		if path == "" || len(c.imports) >= 8 {
			return errors.New("expected a path and at most eight prior policies")
		}
		c.imports = append(c.imports, path)
		return nil
	})
	if err := validateFlagArgs(fs, args); err != nil {
		return 2, err
	}
	if err := fs.Parse(args); err != nil {
		return 2, nil
	}
	if fs.NArg() != 0 || c.dir == "" {
		return 2, errors.New("trust-init requires --dir and no positional arguments")
	}
	if c.upgrade && c.force {
		return 2, errors.New("--upgrade-additive and --force are mutually exclusive")
	}
	if len(c.imports) != 0 && !c.upgrade {
		return 2, errors.New("--import-prior-policy requires --upgrade-additive")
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
	if c.dir, err = resolveExternalPath(repo, c.dir); err != nil {
		return err
	}
	for i, path := range c.imports {
		if c.imports[i], err = resolveExternalPath(repo, path); err != nil {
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

func resolveExternalPath(repo, path string) (string, error) {
	abs, err := filepath.Abs(path)
	if err != nil {
		return "", err
	}
	rel, err := filepath.Rel(repo, abs)
	if err != nil || filepath.IsLocal(rel) {
		return "", errors.New("trust material must be outside the workspace")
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

func trustDirectory(path string, create bool) (*os.Root, error) {
	if create {
		if err := os.MkdirAll(path, 0700); err != nil {
			return nil, err
		}
	}
	d, err := os.OpenRoot(path)
	if err != nil {
		return nil, err
	}
	lst, err := os.Lstat(path)
	real, resolveErr := filepath.EvalSymlinks(path)
	if err != nil || resolveErr != nil || real != path || !safeTrustDirectory(d, lst) {
		d.Close()
		return nil, errors.New("unsafe trust directory identity or permissions")
	}
	return d, nil
}

func safeTrustDirectory(d *os.Root, lst os.FileInfo) bool {
	st, err := d.Stat(".")
	return err == nil && os.SameFile(st, lst) && st.Mode() == os.ModeDir|0700 && st.Sys().(*syscall.Stat_t).Uid == uint32(os.Geteuid())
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
	if err != nil || !safeTrustDirectory(child, lst) {
		child.Close()
		return nil, errors.New("unsafe trust subdirectory")
	}
	return child, nil
}

func (c trustConfig) install(ctx context.Context) error {
	d, err := trustDirectory(c.dir, !c.upgrade)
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
	root, err := trustInventory(d, false)
	if err != nil {
		return err
	}
	_, existing := root[policyFile]
	if c.upgrade && !existing {
		return errors.New("--upgrade-additive requires an existing trust policy")
	}
	keys, err := trustChild(d, "keys", !existing || c.force)
	if err != nil {
		return err
	}
	defer keys.Close()
	// Validate the entire transition before publishing even the sixth key.
	update, err := c.preparePolicy(d, keys, root)
	if err != nil {
		return err
	}
	for _, raw := range update.newKeys {
		defer clear(raw)
	}
	runners, err := trustChild(d, "runners", true)
	if err != nil {
		return err
	}
	defer runners.Close()
	files := c.runnerFiles(runners.Name())
	if err := checkRunnerFiles(runners, files); err != nil {
		return err
	}
	if c.leanRoot != "" {
		if _, err := proof.BuildLocalLoogle(ctx, c.dir, c.leanRoot); err != nil {
			return fmt.Errorf("index pinned Mathlib: %w", err)
		}
		// Recheck the inputs, not a fresh plan: never silently regenerate a
		// key that disappeared during the potentially long index build.
		if err := update.recheck(d, keys, c.force); err != nil {
			return err
		}
		if err := checkRunnerFiles(runners, files); err != nil {
			return err
		}
	}
	if err := update.publish(d, keys); err != nil {
		return err
	}
	for _, file := range files {
		if err := installFile(runners, file.name, file.data, file.mode); err != nil {
			return err
		}
	}
	return nil
}

type runnerFileSpec struct {
	name string
	data []byte
	mode os.FileMode
}

func checkRunnerFiles(runners *os.Root, files []runnerFileSpec) error {
	installed, err := trustInventory(runners, true)
	if err != nil {
		return err
	}
	for _, file := range files {
		if installed[file.name] == file.mode {
			delete(installed, file.name)
		}
	}
	if len(installed) != 0 {
		return errors.New("unexpected runner file or permissions")
	}
	return nil
}

func (c trustConfig) runnerFiles(dir string) []runnerFileSpec {
	// The checkout is an installation input, never a runtime import path.
	var files []runnerFileSpec
	for _, name := range []string{runnerFile, pcRunnerFile, proofRunnerFile, lspRunnerFile} {
		files = append(files, runnerFileSpec{name, c.scripts[name], 0600})
	}
	for _, route := range reviewRoutes {
		shim := func(name, script string, extra ...string) {
			args := append([]string{filepath.Join(dir, script), "--trust-dir", c.dir,
				"--hc-space-bin", c.space, "--hc-bin", c.hc, "--bwrap-bin", c.bwrap,
				"--family", route.family, "--model", route.model}, extra...)
			for i, arg := range args {
				args[i] = "'" + strings.ReplaceAll(arg, "'", `'"'"'`) + "'"
			}
			body := "#!/bin/sh\nexec python3 -I -B " + strings.Join(args, " ") + "\n"
			files = append(files, runnerFileSpec{name, []byte(body), 0700})
		}
		shim("redteam-"+route.family, runnerFile)
		if route.family == "openai" || route.family == "google" || route.family == "deepseek" {
			for _, role := range []string{"strategist", "formalizer", "critic", "simplify-finder", "simplify-editor"} {
				shim("proof-"+role+"-"+route.family, proofRunnerFile, "--role", role)
			}
		}
		for _, role := range []string{"router", "formalist", "a_star", "editor", "drafter"} {
			shim("pc-"+role+"-"+route.family, pcRunnerFile, "--role", role)
		}
	}
	return files
}

// Publish by rename, never by opening an existing path for writing. Even an
// interrupted rotation leaves no truncated file that a signer could consume.
func installFile(dir *os.Root, name string, data []byte, mode os.FileMode) error {
	tmp := ".init-" + rand.Text()
	f, err := dir.OpenFile(tmp, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	_, err = f.Write(data)
	if err = errors.Join(err, f.Chmod(mode), f.Sync(), f.Close()); err == nil {
		err = dir.Rename(tmp, name)
	}
	if err != nil {
		return errors.Join(err, dir.Remove(tmp))
	}
	return syncTrustDirectory(dir)
}

func syncTrustDirectory(dir *os.Root) error {
	dfd, err := dir.Open(".")
	if err != nil {
		return err
	}
	return errors.Join(dfd.Sync(), dfd.Close())
}

// Called only while holding the exclusive trust-root flock. Never follow or
// unlink aliases, or mistake a directory or a special file for a staging file.
func trustInventory(dir *os.Root, executable bool) (map[string]os.FileMode, error) {
	if lst, err := os.Lstat(dir.Name()); err != nil || !safeTrustDirectory(dir, lst) {
		return nil, errors.New("trust directory changed during installation")
	}
	f, err := dir.Open(".")
	if err != nil {
		return nil, err
	}
	defer f.Close()
	names, err := f.Readdirnames(-1)
	if err != nil {
		return nil, err
	}
	files := make(map[string]os.FileMode)
	removed := false
	for _, name := range names {
		st, err := dir.Lstat(name)
		if err != nil || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
			return nil, errors.New("unsafe trust entry")
		}
		staging := strings.HasPrefix(name, ".init-")
		private := st.Mode() == 0600 || executable && st.Mode() == 0700
		if (staging || !st.IsDir()) && (!private || st.Sys().(*syscall.Stat_t).Nlink != 1) {
			return nil, errors.New("unsafe trust file or staging entry")
		}
		if staging {
			if err := dir.Remove(name); err != nil {
				return nil, err
			}
			removed = true
		} else {
			files[name] = st.Mode()
		}
	}
	if removed {
		err = f.Sync()
	}
	return files, err
}

func trustPolicyV3(pubs map[string][]byte) novelty.Policy {
	p := novelty.Policy{
		SchemaVersion: 3, OwnerPub: pubs["owner"], SweepPub: pubs["sweep"],
		RedTeamPubs: map[string][]byte{}, MaxTTLHours: 24, Skew: 300,
		RequireAlphaXiv: true, RequireSemanticScholar: true, RequireOpenAlexKey: true, RequireCrossref: true,
		AllowedRedTeamFamilies: []string{"google", "openai", "deepseek"}, AllowPrivate: true,
		AuxModelFamilyMap: map[string]string{"gemini-helium": "google", "google-ai-ultra/gemini-helium": "google"},
		ModelFamilyMap: map[string]string{
			"opencode-go/deepseek-v4.1-flash": "deepseek",
			"gpt-6.3-astra-persistent":        "openai", "openai/gpt-6.3-astra-persistent": "openai",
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

func readTrustKeys(keys *os.Root, rotate bool) (map[string][]byte, error) {
	files, err := trustInventory(keys, false)
	if err != nil {
		return nil, err
	}
	roles := trustRoles()
	pubs := make(map[string][]byte)
	for name, mode := range files {
		role, ok := strings.CutSuffix(name, ".ed25519")
		if !ok || !slices.Contains(roles, role) || mode != 0600 {
			return nil, errors.New("unexpected key file")
		}
		if !rotate {
			pubs[role], err = trustedPublicKey(keys, name)
			if err != nil {
				return nil, err
			}
		}
	}
	return pubs, nil
}

func readTrustPolicy(d *os.Root, name string) (novelty.Policy, error) {
	raw, err := readPrivateAt(d, name, 1<<20)
	var pinned novelty.Policy
	if err != nil || novelty.Decode(raw, &pinned) != nil {
		return novelty.Policy{}, errors.New("invalid private trust policy")
	}
	// LoadPolicy validates externality, role separation and history. Require
	// the very same policy as the private, single-link file opened by fd.
	p, err := novelty.LoadPolicy(filepath.Join(d.Name(), name))
	if err != nil || p.Digest() != pinned.Digest() {
		return novelty.Policy{}, errors.New("invalid or changed trust policy")
	}
	return p, nil
}

func matchesPolicyKeys(p novelty.Policy, pubs map[string][]byte) bool {
	if !bytes.Equal(p.OwnerPub, pubs["owner"]) || !bytes.Equal(p.SweepPub, pubs["sweep"]) {
		return false
	}
	for family, pub := range p.RedTeamPubs {
		if !bytes.Equal(pub, pubs["redteam-"+family]) {
			return false
		}
	}
	return true
}

func snapshotV2(p novelty.Policy) novelty.PriorPolicy {
	return novelty.PriorPolicy{
		SchemaVersion: 2, Families: []string{"anthropic", "google", "openai"},
		ArchiveManifestSHA256: p.ArchiveManifestSHA256, ModelFamilyMap: p.ModelFamilyMap,
		RequireAlphaXiv: p.RequireAlphaXiv, RequireSemanticScholar: p.RequireSemanticScholar,
		RequireOpenAlexKey: p.RequireOpenAlexKey, RequireCrossref: p.RequireCrossref,
		AllowedRedTeamFamilies: p.AllowedRedTeamFamilies, AlphaXivToolNames: p.AlphaXivToolNames,
		AllowPrivate: p.AllowPrivate, MaxTTLHours: p.MaxTTLHours, Skew: p.Skew,
	}
}

// ResolveArchivalPolicy is the public in-memory validator. It runs the same
// policy.validate (including pairwise ed25519KeyID checks) as LoadPolicy,
// and checks the projection against the expected digest. No compute is granted.
func validateProjection(p, expected novelty.Policy) error {
	var b novelty.ClearanceBundle
	b.Sweep.PolicySHA256 = expected.Digest()
	b.Vote.PolicySHA256 = b.Sweep.PolicySHA256
	_, err := p.ResolveArchivalPolicy(b)
	return err
}

func importV2(path string, pubs map[string][]byte) (novelty.Policy, error) {
	d, err := os.OpenRoot(filepath.Dir(path))
	if err != nil {
		return novelty.Policy{}, err
	}
	defer d.Close()
	p, err := readTrustPolicy(d, filepath.Base(path))
	if err != nil || p.SchemaVersion != 2 || !matchesPolicyKeys(p, pubs) {
		return novelty.Policy{}, errors.New("expected an external v2 policy matching all five original keys")
	}
	return p, nil
}

func (c trustConfig) preserveHistory(next *novelty.Policy, active novelty.Policy, pubs map[string][]byte) error {
	next.ArchiveManifestSHA256 = active.ArchiveManifestSHA256
	next.AlphaXivToolNames = active.AlphaXivToolNames
	switch active.SchemaVersion {
	case 2:
		next.PriorPolicies = []novelty.PriorPolicy{snapshotV2(active)}
	case 3:
		next.PriorPolicies = active.PriorPolicies
		if next.Digest() != active.Digest() {
			return errors.New("v3 policy differs from the installed production routes or permissions")
		}
	}
	for _, path := range c.imports {
		p, err := importV2(path, pubs)
		if err != nil {
			return err
		}
		if active.SchemaVersion == 3 {
			// Retrying the same command must never change a live v3 digest.
			if err := validateProjection(active, p); err != nil {
				return errors.New("prior policy not present in the completed v3 upgrade")
			}
		} else {
			next.PriorPolicies = append(next.PriorPolicies, snapshotV2(p))
		}
	}
	return nil
}

func validateTrustRoot(d *os.Root, files map[string]os.FileMode, next novelty.Policy) error {
	for name, mode := range files {
		switch name {
		case "keys", "runners", "mathlib-index", "rate_state", "templates":
			if mode != os.ModeDir|0700 {
				return errors.New("unsafe trust subdirectory")
			}
		case policyFile, "credentials.env":
			if mode != 0600 {
				return errors.New("unsafe trust file")
			}
		default:
			// Imported v2 files may live beside the active policy. Recognize
			// them on a plain reinstall only by their authenticated projection.
			prior, err := readTrustPolicy(d, name)
			if err != nil || prior.SchemaVersion != 2 || validateProjection(next, prior) != nil {
				return errors.New("unexpected trust root entry")
			}
		}
	}
	return nil
}

type policyUpdate struct {
	previous string            // digest of the validated v2 or v3 policy, empty on fresh install
	original map[string][]byte // verified public keys before the transition
	policy   novelty.Policy
	newKeys  map[string][]byte
	data     []byte // nil for a runner-only v3 reinstall
}

func (c trustConfig) preparePolicy(d, keys *os.Root, files map[string]os.FileMode) (*policyUpdate, error) {
	pubs, err := readTrustKeys(keys, c.force)
	if err != nil {
		return nil, err
	}
	var active novelty.Policy
	if _, exists := files[policyFile]; exists && !c.force {
		active, err = readTrustPolicy(d, policyFile)
		if err != nil || !matchesPolicyKeys(active, pubs) {
			return nil, errors.New("invalid policy or missing/mismatched signing keys")
		}
		if active.SchemaVersion == 2 && !c.upgrade {
			return nil, errors.New("v2 policy detected; use --upgrade-additive to upgrade or resume")
		}
	} else if len(pubs) != 0 {
		return nil, errors.New("missing policy for existing signing keys")
	}
	// A validated v2 inventory can only lack DeepSeek. If it already exists,
	// reuse its verified public key; a v3 inventory cannot lack any role.
	u := &policyUpdate{original: maps.Clone(pubs), newKeys: make(map[string][]byte)}
	if active.SchemaVersion != 0 {
		u.previous = active.Digest()
	}
	for _, role := range trustRoles() {
		if pubs[role] != nil {
			continue
		}
		pub, key, err := ed25519.GenerateKey(rand.Reader)
		if err != nil {
			return nil, err
		}
		pubs[role] = pub
		u.newKeys[role] = append(base64.StdEncoding.AppendEncode(nil, key), '\n')
		clear(key)
	}
	u.policy = trustPolicyV3(pubs)
	if err := c.preserveHistory(&u.policy, active, pubs); err != nil {
		return nil, err
	}
	if err := validateTrustRoot(d, files, u.policy); err != nil {
		return nil, err
	}
	if active.SchemaVersion == 3 {
		return u, nil
	}
	expected := u.policy
	if active.SchemaVersion == 2 {
		expected = active
	}
	if err := validateProjection(u.policy, expected); err != nil {
		return nil, err
	}
	u.data, err = novelty.Canonical(u.policy)
	if err != nil || len(u.data) > 1<<20 {
		return nil, errors.New("invalid or oversized v3 policy")
	}
	return u, nil
}

func (u *policyUpdate) recheck(d, keys *os.Root, rotate bool) error {
	files, err := trustInventory(d, false)
	if err != nil {
		return err
	}
	if err := validateTrustRoot(d, files, u.policy); err != nil {
		return err
	}
	if u.previous != "" {
		active, err := readTrustPolicy(d, policyFile)
		if err != nil || active.Digest() != u.previous {
			return errors.New("trust policy changed during indexing")
		}
	} else if _, exists := files[policyFile]; exists && !rotate {
		return errors.New("unexpected policy during indexing")
	}
	pubs, err := readTrustKeys(keys, rotate)
	if err != nil || !maps.EqualFunc(u.original, pubs, bytes.Equal) {
		return errors.New("signing keys changed during indexing")
	}
	return nil
}

func (u *policyUpdate) publish(d, keys *os.Root) error {
	// A resumed rename may have preceded its directory sync. Make the
	// recovered entry durable before proceeding to the next publication.
	if u.data == nil {
		return syncTrustDirectory(d)
	}
	if len(u.newKeys) == 0 {
		if err := syncTrustDirectory(keys); err != nil {
			return err
		}
	}
	for role, raw := range u.newKeys {
		if err := installFile(keys, role+".ed25519", raw, 0600); err != nil {
			return err
		}
	}
	pubs, err := readTrustKeys(keys, false)
	if err != nil || !matchesPolicyKeys(u.policy, pubs) {
		return errors.New("failed to verify installed signing keys")
	}
	if err := installFile(d, policyFile, u.data, 0600); err != nil {
		return err
	}
	installed, err := readTrustPolicy(d, policyFile)
	if err != nil || installed.Digest() != u.policy.Digest() {
		return errors.New("failed to verify installed policy")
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
	if len(raw) != 89 {
		return nil, errors.New("invalid signing key length")
	}
	key, err := base64.StdEncoding.Strict().DecodeString(string(raw))
	defer clear(key)
	if err != nil || len(key) != ed25519.PrivateKeySize || base64.StdEncoding.EncodeToString(key)+"\n" != string(raw) || !bytes.Equal(key, ed25519.NewKeyFromSeed(key[:ed25519.SeedSize])) {
		return nil, errors.New("invalid signing key")
	}
	return bytes.Clone(key[ed25519.SeedSize:]), nil
}
