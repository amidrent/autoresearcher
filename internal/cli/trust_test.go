package cli

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/base64"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
	"testing"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/paper"
	"autoresearcher/internal/proof"
	"autoresearcher/internal/v6/tracks"
)

func trustArgs(dir, templates string) []string {
	return []string{"trust-init", "--dir", dir, "--templates-dir", templates,
		"--hc-space-bin", "/bin/false", "--hc-bin", "/bin/false", "--bwrap-bin", "/bin/false"}
}

func runTrust(t *testing.T, want int, args ...string) string {
	t.Helper()
	var out bytes.Buffer
	if got := Run(t.Context(), args, &out, &out); got != want {
		t.Fatalf("trust-init exit %d, want %d: %s", got, want, out.String())
	}
	return out.String()
}

func trustMode(t *testing.T, name string, want os.FileMode) {
	t.Helper()
	st, err := os.Lstat(name)
	if err != nil || st.Mode() != want {
		t.Fatalf("%s: expected mode %v, stat %v (%v)", name, want, st, err)
	}
}

func trustRead(t *testing.T, name string) string {
	t.Helper()
	data, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func checkTrust(t *testing.T, dir, output string) map[string]string {
	t.Helper()
	for _, rel := range []string{".", "keys", "runners"} {
		trustMode(t, filepath.Join(dir, rel), os.ModeDir|0700)
	}
	path := filepath.Join(dir, "clearance-policy.json")
	trustMode(t, path, 0600)
	p, err := novelty.LoadPolicy(path)
	if err != nil {
		t.Fatal(err)
	}
	if p.SchemaVersion != 3 || !p.RequireAlphaXiv || !p.RequireCrossref || !p.RequireSemanticScholar ||
		!p.RequireOpenAlexKey || !p.AllowPrivate || !slices.Equal(p.AllowedRedTeamFamilies, []string{"google", "openai", "deepseek"}) {
		t.Fatal("not the production policy")
	}
	for _, model := range []string{"gemini-helium", "google-ai-ultra/gemini-helium"} {
		if family, ok := p.AllowsAuxModel(model); !ok || family != "google" || p.ModelToFamily(model) != "" || len(p.AuxModelFamilyMap) != 2 {
			t.Fatalf("invalid auxiliary policy for %s", model)
		}
	}
	for model, family := range map[string]string{"gemini-4-neon": "google", "gpt-6.3-astra": "openai",
		"deepseek-v4.1-flash": "deepseek", "opencode-go/deepseek-v4.1-flash": "deepseek",
		"gpt-6.3-astra-persistent": "openai", "claude-opus-5-5-high": "anthropic"} {
		if p.ModelToFamily(model) != family {
			t.Fatalf("missing %s binding", model)
		}
	}
	keys := map[string]string{}
	files, err := os.ReadDir(filepath.Join(dir, "keys"))
	if err != nil || len(files) != 6 {
		t.Fatal("expected exactly six signing keys")
	}
	for name, pub := range map[string][]byte{"owner": p.OwnerPub, "sweep": p.SweepPub,
		"redteam-google": p.RedTeamPubs["google"], "redteam-openai": p.RedTeamPubs["openai"],
		"redteam-anthropic": p.RedTeamPubs["anthropic"], "redteam-deepseek": p.RedTeamPubs["deepseek"]} {
		file := filepath.Join(dir, "keys", name+".ed25519")
		trustMode(t, file, 0600)
		raw := trustRead(t, file)
		keys[name] = strings.TrimSpace(raw)
		if len(raw) != 89 || raw != keys[name]+"\n" {
			t.Fatal("noncanonical signing key", name)
		}
		key, err := base64.StdEncoding.Strict().DecodeString(keys[name])
		if err != nil || len(key) != ed25519.PrivateKeySize || !bytes.Equal(ed25519.NewKeyFromSeed(key[:32]), key) ||
			!bytes.Equal(key[32:], pub) || strings.Contains(output+trustRead(t, path), keys[name]) {
			t.Fatalf("bad or disclosed %s key", name)
		}
	}
	return keys
}

func TestTrustInitPolicyPreservationAndRotation(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "new", "trust")
	templates := filepath.Join(t.TempDir(), "templates")
	args := trustArgs(dir, templates)
	keys := checkTrust(t, dir, runTrust(t, 0, args...))
	if _, err := os.Lstat(templates); !os.IsNotExist(err) {
		t.Fatal("created deprecated templates directory")
	}
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	copyPath := filepath.Join(dir, "runners", "ar-redteam-runner.py")
	trustMode(t, copyPath, 0600)
	if trustRead(t, copyPath) != trustRead(t, filepath.Join(repo, "scripts/ar-redteam-runner.py")) {
		t.Fatal("runner snapshot differs from installation source")
	}
	for family, model := range map[string]string{"google": "gemini-4-neon", "openai": "gpt-6.3-astra",
		"anthropic": "claude-opus-5-5-high", "deepseek": "deepseek-v4.1-flash"} {
		path := filepath.Join(dir, "runners", "redteam-"+family)
		trustMode(t, path, 0700)
		shim := trustRead(t, path)
		if !strings.HasPrefix(shim, "#!/bin/sh\nexec python3 -I -B '"+copyPath+"' ") ||
			!strings.Contains(shim, "'--family' '"+family+"' '--model' '"+model+"'") ||
			strings.Contains(shim, "--template") || strings.Contains(shim, templates) || strings.Contains(shim, repo+"/scripts/") {
			t.Fatalf("unisolated %s route", family)
		}
	}
	if err := os.Mkdir(templates, 0700); err != nil {
		t.Fatal(err)
	}
	pi := filepath.Join(templates, "pi-neon-ro.md")
	if err := os.WriteFile(pi, []byte("owner-managed"), 0600); err != nil {
		t.Fatal(err)
	}
	preserved := checkTrust(t, dir, runTrust(t, 0, args...))
	if trustRead(t, pi) != "owner-managed" {
		t.Fatal("overwrote owner template")
	}
	for role, key := range keys {
		if key != preserved[role] {
			t.Fatal("reinstall unexpectedly rotated", role)
		}
	}
	if err := os.Remove(filepath.Join(dir, "keys", "owner.ed25519")); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
	if strings.TrimSpace(trustRead(t, filepath.Join(dir, "keys", "sweep.ed25519"))) != keys["sweep"] {
		t.Fatal("partial install changed remaining keys")
	}
	rotated := checkTrust(t, dir, runTrust(t, 0, append(args, "--force")...))
	for role, key := range keys {
		if key == rotated[role] {
			t.Fatal("--force did not rotate", role)
		}
	}
}

func TestTrustInitRejectsLocalSymlinkAndUnsafeMaterial(t *testing.T) {
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	templates := filepath.Join(t.TempDir(), "templates")
	link := filepath.Join(t.TempDir(), "link")
	if err := os.Symlink(repo, link); err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"", ".", repo, filepath.Join(repo, "new-trust"), link, filepath.Join(link, "new-trust")} {
		runTrust(t, 2, trustArgs(path, templates)...)
	}
	dir := t.TempDir()
	if err := os.Chmod(dir, 0700); err != nil {
		t.Fatal(err)
	}
	args := trustArgs(dir, templates)
	runTrust(t, 2, append(args, "--hc-bin", "hc")...)
	if err := os.Symlink(t.TempDir(), filepath.Join(dir, "keys")); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, append(args, "--force")...)
	dir = filepath.Join(t.TempDir(), "trust")
	args = trustArgs(dir, templates)
	runTrust(t, 0, args...)
	owner := filepath.Join(dir, "keys", "owner.ed25519")
	if err := os.Chmod(owner, 0644); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
	if err := os.Chmod(owner, 0600); err != nil {
		t.Fatal(err)
	}
	sweep := trustRead(t, filepath.Join(dir, "keys", "sweep.ed25519"))
	if err := os.WriteFile(owner, []byte(sweep), 0600); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
	if err := os.Remove(filepath.Join(dir, "clearance-policy.json")); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
}

func TestTrustInitDirectoryBoundaries(t *testing.T) {
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	parent := t.TempDir()
	link := filepath.Join(parent, "alias")
	if err := os.Symlink(repo, link); err != nil {
		t.Fatal(err)
	}
	dir, templates := filepath.Join(parent, "trust"), t.TempDir()
	for _, mode := range []os.FileMode{0755, 0777} {
		unsafe := t.TempDir()
		if err := os.Chmod(unsafe, mode); err != nil {
			t.Fatal(err)
		}
		runTrust(t, 2, trustArgs(unsafe, templates)...)
	}
	if err := os.Chmod(templates, 0777); err != nil {
		t.Fatal(err)
	}
	// Even a symlink, a checkout path or an unsafe directory must be ignored.
	for _, path := range []string{templates, repo, filepath.Join(repo, "templates"), link, filepath.Join(link, "templates")} {
		runTrust(t, 0, trustArgs(dir, path)...)
	}
	if names, err := os.ReadDir(templates); err != nil || len(names) != 0 {
		t.Fatal("deprecated templates flag caused a write")
	}
	if err := os.Chmod(templates, 0775); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 0, trustArgs(dir, templates)...)
	// A relative symlink to another directory inside the root must also fail.
	if err := os.Rename(filepath.Join(dir, "runners"), filepath.Join(dir, "real")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("real", filepath.Join(dir, "runners")); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, trustArgs(dir, templates)...)
}

func TestTrustInitRejectsAliasedPrivateFiles(t *testing.T) {
	for _, tc := range []struct{ path, damage string }{
		{"keys/owner.ed25519", "hardlink"}, {"clearance-policy.json", "hardlink"},
		{"clearance-policy.json", "mode"}, {"clearance-policy.json", "symlink"},
	} {
		t.Run(tc.path+"/"+tc.damage, func(t *testing.T) {
			dir := filepath.Join(t.TempDir(), "trust")
			args := trustArgs(dir, filepath.Join(t.TempDir(), "templates"))
			runTrust(t, 0, args...)
			path := filepath.Join(dir, tc.path)
			var err error
			switch tc.damage {
			case "hardlink":
				err = os.Link(path, path+".alias")
			case "mode":
				err = os.Chmod(path, 0644)
			case "symlink":
				if err = os.Rename(path, path+".real"); err == nil {
					err = os.Symlink(filepath.Base(path)+".real", path)
				}
			}
			if err != nil {
				t.Fatal(err)
			}
			runTrust(t, 2, args...)
		})
	}
}

func trustOK(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

// Create the exact on-disk v2 state, optionally past the DeepSeek rename.
// Use a non-default policy: replay must retain every historical field.
func legacyTrust(t *testing.T, partial bool) (string, novelty.Policy) {
	t.Helper()
	dir := filepath.Join(t.TempDir(), "trust")
	for _, child := range []string{"keys", "runners"} {
		trustOK(t, os.MkdirAll(filepath.Join(dir, child), 0700))
	}
	k := testkeys.New(t)
	k.P.ArchiveManifestSHA256 = strings.Repeat("b", 64)
	k.P.AlphaXivToolNames = []string{"lookup", "fulltext"}
	k.P.RequireAlphaXiv, k.P.RequireCrossref = true, true
	k.P.RequireSemanticScholar, k.P.RequireOpenAlexKey = true, true
	k.P.AllowedRedTeamFamilies = []string{"anthropic", "google"}
	k.P.AllowPrivate, k.P.MaxTTLHours = true, 21
	testkeys.Write(t, filepath.Join(dir, policyFile), k.P)
	if partial {
		_, key, err := ed25519.GenerateKey(nil)
		trustOK(t, err)
		k.Priv["deepseek"] = key
	}
	for role, key := range k.Priv {
		if role != "owner" && role != "sweep" {
			role = "redteam-" + role
		}
		trustOK(t, os.WriteFile(filepath.Join(dir, "keys", role+".ed25519"), []byte(base64.StdEncoding.EncodeToString(key)+"\n"), 0600))
	}
	return dir, k.P
}

// Check inode identity as well as bytes: reinstall must not rewrite a key
// even if it would be re-encoded to precisely the same bytes.
func pinnedTrust(t *testing.T, dir string, includePolicy bool) func() {
	t.Helper()
	paths, err := filepath.Glob(filepath.Join(dir, "keys", "*.ed25519"))
	trustOK(t, err)
	if includePolicy {
		paths = append(paths, filepath.Join(dir, policyFile))
	}
	var checks []func()
	for _, path := range paths {
		before, err := os.Lstat(path)
		if os.IsNotExist(err) {
			continue
		}
		trustOK(t, err)
		var data string
		if before.Mode().IsRegular() {
			data = trustRead(t, path)
		}
		checks = append(checks, func() {
			after, err := os.Lstat(path)
			if err != nil || !os.SameFile(before, after) || before.Mode() != after.Mode() || before.Mode().IsRegular() && trustRead(t, path) != data {
				t.Fatal("changed trust material", path)
			}
		})
	}
	return func() {
		for _, check := range checks {
			check()
		}
	}
}

func staleTrustFiles(t *testing.T, dir string) func() {
	t.Helper()
	stale := map[string]os.FileMode{".init-policy": 0600, "keys/.init-secret": 0600,
		"runners/.init-script": 0600, "runners/.init-shim": 0700}
	for path, mode := range stale {
		trustOK(t, os.WriteFile(filepath.Join(dir, path), []byte("interrupted"), mode))
	}
	return func() {
		for path := range stale {
			if _, err := os.Lstat(filepath.Join(dir, path)); !os.IsNotExist(err) {
				t.Fatal("stale staging file", path)
			}
		}
	}
}

func TestTrustInitAdditiveCrashRecovery(t *testing.T) {
	for _, partial := range []bool{false, true} {
		t.Run(fmt.Sprintf("sixth-key-installed=%t", partial), func(t *testing.T) {
			dir, active := legacyTrust(t, partial)
			plain := trustArgs(dir, filepath.Join(t.TempDir(), "unused"))
			unchanged := pinnedTrust(t, dir, false)
			if msg := runTrust(t, 2, plain...); !strings.Contains(msg, "--upgrade-additive") || strings.Contains(msg, "--force") {
				t.Fatal("missing safe recovery advice", msg)
			}
			args := append(slices.Clone(plain), "--upgrade-additive")
			policies := []novelty.Policy{active}
			for i, path := range []string{filepath.Join(dir, "clearance-policy-18.json"), filepath.Join(t.TempDir(), "outside.json")} {
				prior := active
				prior.MaxTTLHours = 18 - i
				prior.AlphaXivToolNames = []string{"archived"}
				prior.ArchiveManifestSHA256 = strings.Repeat("f", 64)
				prior.ModelFamilyMap = map[string]string{"retired": "anthropic"}
				testkeys.Write(t, path, prior)
				policies = append(policies, prior)
				args = append(args, "--import-prior-policy", path)
			}
			clean := staleTrustFiles(t, dir)
			checkTrust(t, dir, runTrust(t, 0, args...))
			clean()
			unchanged()
			p, err := novelty.LoadPolicy(filepath.Join(dir, policyFile))
			trustOK(t, err)
			if p.ArchiveManifestSHA256 != active.ArchiveManifestSHA256 || !slices.Equal(p.AlphaXivToolNames, active.AlphaXivToolNames) ||
				len(p.PriorPolicies) != len(policies) || p.ModelToFamily("retired") != "" || p.MaxTTLHours != 24 {
				t.Fatal("lost history or leaked archival privileges")
			}
			for i, prior := range policies {
				var b novelty.ClearanceBundle
				b.Sweep.PolicySHA256, b.Vote.PolicySHA256 = prior.Digest(), prior.Digest()
				resolved, err := p.ResolveArchivalPolicy(b)
				if err != nil || resolved.Digest() != prior.Digest() || p.PriorPolicies[i].MaxTTLHours != prior.MaxTTLHours {
					t.Fatalf("prior %d did not reconstruct: %v", i, err)
				}
			}
			// Crash after policy publication: shims are incomplete, not authority.
			unchanged = pinnedTrust(t, dir, true)
			for _, retry := range [][]string{args, plain} {
				shim := filepath.Join(dir, "runners", "pc-router-deepseek")
				trustOK(t, os.Remove(shim))
				clean := staleTrustFiles(t, dir)
				checkTrust(t, dir, runTrust(t, 0, retry...))
				unchanged()
				clean()
				trustMode(t, shim, 0700)
				entries, err := os.ReadDir(filepath.Join(dir, "runners"))
				if err != nil || len(entries) != 4+4+20+15 {
					t.Fatal("incorrect installed runner inventory")
				}
			}
		})
	}
}

func TestTrustInitUpgradeFlagsAndLock(t *testing.T) {
	dir, _ := legacyTrust(t, false)
	args := trustArgs(dir, "ignored")
	upgrade := append(slices.Clone(args), "--upgrade-additive")
	unchanged := pinnedTrust(t, dir, true)
	runTrust(t, 2, append(args, "--import-prior-policy", filepath.Join(dir, policyFile))...)
	runTrust(t, 2, append(upgrade, "--force")...)
	empty := filepath.Join(t.TempDir(), "absent")
	runTrust(t, 2, append(trustArgs(empty, "ignored"), "--upgrade-additive")...)
	if _, err := os.Lstat(empty); !os.IsNotExist(err) {
		t.Fatal("upgrade created a fresh root")
	}
	lock, err := os.Open(dir)
	trustOK(t, err)
	defer lock.Close()
	trustOK(t, syscall.Flock(int(lock.Fd()), syscall.LOCK_EX|syscall.LOCK_NB))
	clean := staleTrustFiles(t, dir)
	runTrust(t, 2, upgrade...)
	trustMode(t, filepath.Join(dir, ".init-policy"), 0600)
	trustMode(t, filepath.Join(dir, "keys/.init-secret"), 0600)
	trustMode(t, filepath.Join(dir, "runners/.init-shim"), 0700)
	unchanged()
	trustOK(t, syscall.Flock(int(lock.Fd()), syscall.LOCK_UN))
	checkTrust(t, dir, runTrust(t, 0, upgrade...))
	clean()
}

func TestTrustInitRejectsInvalidImportsBeforePublication(t *testing.T) {
	dir, active := legacyTrust(t, false)
	args := append(trustArgs(dir, "ignored"), "--upgrade-additive")
	unchanged := pinnedTrust(t, dir, true)
	fixtureRunner(t, t.TempDir())
	for _, damage := range []string{"missing", "mode", "symlink", "hardlink", "local", "invalid", "v3", "duplicate", "too-many", "owner", "sweep", "google", "openai", "anthropic"} {
		t.Run(damage, func(t *testing.T) {
			path := filepath.Join(t.TempDir(), "prior.json")
			p, err := novelty.LoadPolicy(filepath.Join(dir, policyFile))
			trustOK(t, err)
			p.MaxTTLHours = 18
			testkeys.Write(t, path, p)
			cmd := slices.Clone(args)
			switch damage {
			case "missing":
				trustOK(t, os.Remove(path))
			case "mode":
				trustOK(t, os.Chmod(path, 0644))
			case "symlink":
				trustOK(t, os.Symlink(path, path+".alias"))
				path += ".alias"
			case "hardlink":
				trustOK(t, os.Link(path, path+".alias"))
			case "local":
				path = "local-policy.json"
				testkeys.Write(t, path, p)
			case "invalid":
				trustOK(t, os.WriteFile(path, []byte("{}"), 0600))
			case "v3":
				other := filepath.Join(t.TempDir(), "other")
				runTrust(t, 0, trustArgs(other, "ignored")...)
				path = filepath.Join(other, policyFile)
			case "duplicate":
				testkeys.Write(t, path, active)
			case "too-many":
				for i := range 7 {
					p.MaxTTLHours = i + 1
					other := filepath.Join(t.TempDir(), "other.json")
					testkeys.Write(t, other, p)
					cmd = append(cmd, "--import-prior-policy", other)
				}
			default:
				pub, _, err := ed25519.GenerateKey(nil)
				trustOK(t, err)
				switch damage {
				case "owner":
					p.OwnerPub = pub
				case "sweep":
					p.SweepPub = pub
				default:
					p.RedTeamPubs[damage] = pub
				}
				testkeys.Write(t, path, p)
			}
			runTrust(t, 2, append(cmd, "--import-prior-policy", path)...)
			unchanged()
			if _, err := os.Lstat(filepath.Join(dir, "keys/redteam-deepseek.ed25519")); !os.IsNotExist(err) {
				t.Fatal("installed a key despite invalid import")
			}
		})
	}
}

func TestTrustInitAdditiveRejectsCorruption(t *testing.T) {
	for _, damage := range []string{"missing-policy", "short", "trailing", "base64", "bad-seed", "duplicate-key", "key-symlink", "missing-key", "wrong-key", "v3-key", "v3-history", "v3-routes"} {
		t.Run(damage, func(t *testing.T) {
			dir, _ := legacyTrust(t, true)
			args := append(trustArgs(dir, "ignored"), "--upgrade-additive")
			policy := filepath.Join(dir, policyFile)
			key := filepath.Join(dir, "keys/redteam-deepseek.ed25519")
			owner := filepath.Join(dir, "keys/owner.ed25519")
			raw := trustRead(t, key)
			switch damage {
			case "missing-policy":
				trustOK(t, os.Remove(policy))
			case "short":
				trustOK(t, os.WriteFile(key, []byte(raw[:88]), 0600))
			case "trailing":
				trustOK(t, os.WriteFile(key, []byte(raw+"\n"), 0600))
			case "base64":
				trustOK(t, os.WriteFile(key, []byte("!"+raw[1:]), 0600))
			case "bad-seed":
				data, err := base64.StdEncoding.DecodeString(raw)
				trustOK(t, err)
				data[0] ^= 1 // The public half is still correct and independent.
				trustOK(t, os.WriteFile(key, []byte(base64.StdEncoding.EncodeToString(data)+"\n"), 0600))
			case "duplicate-key":
				trustOK(t, os.WriteFile(key, []byte(trustRead(t, owner)), 0600))
			case "key-symlink":
				trustOK(t, os.Remove(key))
				trustOK(t, os.Symlink("owner.ed25519", key))
			case "missing-key":
				trustOK(t, os.Remove(owner))
			case "wrong-key":
				trustOK(t, os.WriteFile(owner, []byte(raw), 0600))
			default:
				runTrust(t, 0, args...)
				p, err := novelty.LoadPolicy(policy)
				trustOK(t, err)
				switch damage {
				case "v3-key":
					p.RedTeamPubs["deepseek"] = testkeys.New(t).P.OwnerPub
				case "v3-history":
					p.PriorPolicies[0].Families = []string{"anthropic", "deepseek", "google"}
				case "v3-routes":
					p.AllowedRedTeamFamilies = append(p.AllowedRedTeamFamilies, "anthropic")
				}
				testkeys.Write(t, policy, p)
			}
			unchanged := pinnedTrust(t, dir, true)
			runTrust(t, 2, args...)
			unchanged()
		})
	}
}

func TestTrustInitRejectsUnsafeCrashDebris(t *testing.T) {
	for _, path := range []string{"extra", "keys/extra", "runners/extra", ".init-exec", "keys/.init-exec", "runners/.init-wide", "runners/.init-dir", "keys/.init-link", ".init-alias", "runners/redteam-google"} {
		t.Run(path, func(t *testing.T) {
			dir, _ := legacyTrust(t, false)
			file := filepath.Join(dir, path)
			target := filepath.Join(t.TempDir(), "target")
			trustOK(t, os.WriteFile(target, []byte("untouched"), 0600))
			switch filepath.Base(path) {
			case ".init-exec":
				trustOK(t, os.WriteFile(file, nil, 0700))
			case ".init-wide":
				trustOK(t, os.WriteFile(file, nil, 0600))
				trustOK(t, os.Chmod(file, 0644))
			case ".init-dir":
				trustOK(t, os.Mkdir(file, 0700))
			case ".init-link", "redteam-google":
				trustOK(t, os.Symlink(target, file))
			case ".init-alias":
				trustOK(t, os.Link(target, file))
			default:
				trustOK(t, os.WriteFile(file, []byte("unexpected"), 0600))
			}
			before, err := os.Lstat(file)
			trustOK(t, err)
			unchanged := pinnedTrust(t, dir, true)
			runTrust(t, 2, append(trustArgs(dir, "ignored"), "--upgrade-additive")...)
			unchanged()
			after, err := os.Lstat(file)
			if err != nil || !os.SameFile(before, after) || trustRead(t, target) != "untouched" {
				t.Fatal("removed or changed unrecognized file")
			}
			if _, err := os.Lstat(filepath.Join(dir, "keys/redteam-deepseek.ed25519")); !os.IsNotExist(err) {
				t.Fatal("published a partial upgrade despite unsafe debris")
			}
		})
	}
}

func TestTrustInitUpgradePreservesLegacyTemplatesDirectory(t *testing.T) {
	dir, _ := legacyTrust(t, false)
	templates := filepath.Join(dir, "templates")
	trustOK(t, os.Mkdir(templates, 0700))
	template := filepath.Join(templates, "pi-neon-ro.md")
	trustOK(t, os.WriteFile(template, []byte("legacy v0.4.0 template\n"), 0600))
	before, err := os.Lstat(template)
	trustOK(t, err)
	unchangedContents := func() {
		t.Helper()
		trustMode(t, templates, os.ModeDir|0700)
		trustMode(t, template, 0600)
		after, err := os.Lstat(template)
		if err != nil || !os.SameFile(before, after) || trustRead(t, template) != "legacy v0.4.0 template\n" {
			t.Fatal("modified legacy templates directory")
		}
	}
	unchangedKeys := pinnedTrust(t, dir, false)
	runTrust(t, 0, append(trustArgs(dir, "ignored"), "--upgrade-additive")...)
	unchangedKeys()
	unchangedContents()
	// The upgraded root must accept subsequent idempotent installs too.
	unchangedRoot := pinnedTrust(t, dir, true)
	runTrust(t, 0, trustArgs(dir, "ignored")...)
	unchangedRoot()
	unchangedContents()

	for _, damage := range []string{"symlink", "file", "mode"} {
		t.Run(damage, func(t *testing.T) {
			dir, _ := legacyTrust(t, false)
			templates := filepath.Join(dir, "templates")
			switch damage {
			case "symlink":
				target := t.TempDir()
				trustOK(t, os.WriteFile(filepath.Join(target, "pi-neon-ro.md"), []byte("untouched"), 0600))
				trustOK(t, os.Symlink(target, templates))
			case "file":
				trustOK(t, os.WriteFile(templates, []byte("not a directory"), 0600))
			case "mode":
				trustOK(t, os.Mkdir(templates, 0700))
				trustOK(t, os.Chmod(templates, 0755))
			}
			unchanged := pinnedTrust(t, dir, true)
			runTrust(t, 2, append(trustArgs(dir, "ignored"), "--upgrade-additive")...)
			unchanged()
			if _, err := os.Lstat(filepath.Join(dir, "keys", "redteam-deepseek.ed25519")); !os.IsNotExist(err) {
				t.Fatal("published a partial upgrade despite unsafe templates entry")
			}
		})
	}
}

func TestReadRunnerRejectsUnsafeSource(t *testing.T) {
	repo := t.TempDir()
	if err := os.Mkdir(filepath.Join(repo, "scripts"), 0700); err != nil {
		t.Fatal(err)
	}
	name := filepath.Join(repo, "scripts", runnerFile)
	if err := os.Symlink("/bin/true", name); err != nil {
		t.Fatal(err)
	}
	if _, err := readRunner(repo, runnerFile); err == nil {
		t.Fatal("accepted symlinked script")
	}
	if err := os.Remove(name); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(name, make([]byte, (1<<20)+1), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := readRunner(repo, runnerFile); err == nil {
		t.Fatal("accepted oversized script")
	}
}

func fixtureRunner(t *testing.T, home string) string {
	t.Helper()
	repo, err := tracks.FindRepoRoot("")
	if err != nil {
		t.Fatal(err)
	}
	// Use a disposable checkout and a synthetic passwd home. The integration
	// test must neither mutate the checkout nor consult the owner's OAuth file.
	data := fmt.Sprintf("import pwd, types\npwd.getpwuid = lambda uid: types.SimpleNamespace(pw_dir=%q)\n", home)
	data += trustRead(t, filepath.Join(repo, "scripts", runnerFile))
	fixture := t.TempDir()
	inputs := map[string]string{"scripts/" + runnerFile: data, "research/v6/do_not_duplicate_2026_12.json": "{}"}
	for _, name := range []string{pcRunnerFile, proofRunnerFile, lspRunnerFile} {
		inputs["scripts/"+name] = trustRead(t, filepath.Join(repo, "scripts", name))
	}
	for rel, content := range inputs {
		path := filepath.Join(fixture, rel)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(fixture)
	return filepath.Join(fixture, "scripts", runnerFile)
}

// Pin the expected family independently of the installed shim's argv.
func expectInstalledFamily(t *testing.T, home, family string) {
	t.Helper()
	if err := os.WriteFile(filepath.Join(home, "expected-family"), []byte(family), 0600); err != nil {
		t.Fatal(err)
	}
}

// Both installed L3 and PC shims must recover their answer from the correct
// provider transcript. Neither gets a usable PTY frame.
const installedSessionFixture = `#!/usr/bin/python3 -B
import json, os, pathlib, re, sys
home = pathlib.Path(os.environ['HOME'])
family = (home/'expected-family').read_text()
def mount(flag, target):
    source, = [pathlib.Path(sys.argv[i+1]) for i, arg in enumerate(sys.argv)
               if arg == flag and sys.argv[i+2] == str(target)]
    return source
if sys.argv[1] == 'Autoresearcher':
    if '--raw' not in sys.argv or '--no-session' in sys.argv or '--template' in sys.argv:
        sys.exit(1)
    inner = sys.argv[sys.argv.index('--', sys.argv.index('--')+1)+1:]
    if family == 'deepseek':
        if inner[:5] != ['/usr/local/bin/pi', '--provider', 'opencode-go', '--model', 'deepseek-v4.1-flash']:
            sys.exit(1)
        if inner[inner.index('--tools')+1] != 'read,grep,find,ls' or '--no-skills' not in inner:
            sys.exit(1)
        if inner[inner.index('--session-dir')+1] != '/run/ar-transcript':
            sys.exit(1)
        path = mount('--bind', '/run/ar-transcript')
    elif family == 'google':
        if inner != [str(home/'.local/bin/agy'), '--no-server', '--dangerously-skip-permissions',
                     '--model', 'gemini-4-neon-high']:
            sys.exit(1)
        agy = home/'.gemini/antigravity-cli'
        settings = mount('--ro-bind', agy/'settings.json')
        if json.loads(settings.read_bytes())['useG1Credits'] is not False:
            sys.exit(1)
        path = mount('--bind', agy/'brain')
    else:
        sys.exit(1)
    if not path.is_dir() or any(path.iterdir()):
        sys.exit(1)
    (home/'session').write_text(str(path))
def record(text):
    session = pathlib.Path((home/'session').read_text())
    if family == 'google':
        log = session/'conversation/.system_generated/logs/transcript_full.jsonl'
        log.parent.mkdir(parents=True)
        entry = dict(type='PLANNER_RESPONSE', source='MODEL', model='gemini-4-neon-high', content=text)
    else:
        log = session/'run.jsonl'
        msg = dict(role='assistant', provider='opencode-go', model='deepseek-v4.1-flash', content=[dict(type='text', text=text)])
        entry = dict(type='message', message=msg)
    log.write_text(json.dumps(entry)+'\n')
    return 'scrollback rotated'
`

func TestTrustInitRunnerWithScrubbedEnvironment(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	source := fixtureRunner(t, home)
	dir := filepath.Join(home, "owner's trust $HOME")
	bin := filepath.Join(home, "mock core")
	const core = installedSessionFixture + `
nonce = home / 'nonce'
cmd = sys.argv[1]
if cmd == 'keep':
    print('{"keep":false}')
elif cmd == 'wait':
    print('{"ended":true,"status":"idle","reason":"status"}')
elif cmd == 'send':
    nonce.write_text(re.search(r'nonce=([a-f0-9]{32})', sys.argv[-1]).group(1))
    print('{"started":true,"wait":{"ended":true,"status":"done","reason":"status"}}')
elif cmd == 'read':
    payload = '{"verdict":"INCONCLUSIVE","summary":"checked","killed_by_urls":[]}'
    print(json.dumps(dict(complete=True, text=record(f'BEGIN-{nonce.read_text()}\n{payload}\nEND-{nonce.read_text()}'))))
elif cmd not in ('Autoresearcher', 'kill', 'rm'):
    sys.exit(1)
`
	if err := os.WriteFile(bin, []byte(core), 0700); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 0, "trust-init", "--dir", dir, "--hc-space-bin", bin, "--hc-bin", bin, "--bwrap-bin", "/bin/false")
	if _, err := os.Lstat(filepath.Join(home, ".config/herdr-core/templates")); !os.IsNotExist(err) {
		t.Fatal("trust-init created global templates")
	}
	runners := filepath.Join(dir, "runners")
	// Neither a changed/missing source nor a sibling stdlib shadow may affect
	// the installed shim. Run it under the real Go transport environment.
	for _, file := range []string{source, filepath.Join(runners, "json.py")} {
		if err := os.WriteFile(file, []byte("raise SystemExit(99)\n"), 0600); err != nil {
			t.Fatal(err)
		}
	}
	runInstalledShim(t, home, runners)
	if err := os.Remove(source); err != nil {
		t.Fatal(err)
	}
	runInstalledShim(t, home, runners)
}

func TestPCInstallUpgradeAndSignatureInterop(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	fixtureRunner(t, home)
	dir, bin := filepath.Join(home, "external trust"), filepath.Join(home, "fake core")
	const core = installedSessionFixture + `
cmd = sys.argv[1]
if cmd == 'keep':
    print('{"keep":false}')
elif cmd == 'wait':
    print('{"ended":true,"status":"idle","reason":"status"}')
elif cmd == 'send':
    (home/'nonce').write_text(re.search(r'nonce=([a-f0-9]{32})',sys.argv[-1]).group(1))
    (home/'role').write_text('router' if sys.argv[-1].startswith('Select a proof format') else 'editor')
    print('{"started":true,"wait":{"ended":true,"status":"done","reason":"status"}}')
elif cmd == 'read':
    nonce = (home/'nonce').read_text()
    if (home/'role').read_text() == 'editor':
        audit = dict(schema_version='ar.editor_audit.v1', page_visual_checks=[], findings=[], prior_finding_resolutions=[], verdict='APPROVE', downgrade_to='')
    else:
        audit = dict(mode='full_proof',proof_allocation=dict(main_text=['Solution.main'],appendix=[],blueprint=[]))
    payload = json.dumps(dict(report='A short proof of α < β.\n',structured=audit))
    print(json.dumps(dict(complete=True, text=record(f'BEGIN-{nonce}\n{payload}\nEND-{nonce}'))))
elif cmd not in ('Autoresearcher','kill','rm'):
    sys.exit(1)
`
	if err := os.WriteFile(bin, []byte(core), 0700); err != nil {
		t.Fatal(err)
	}
	args := []string{"trust-init", "--dir", dir, "--hc-space-bin", bin, "--hc-bin", bin, "--bwrap-bin", "/bin/false"}
	keys := checkTrust(t, dir, runTrust(t, 0, args...))
	runners := filepath.Join(dir, "runners")
	policy := filepath.Join(dir, policyFile)
	p, err := novelty.LoadPolicy(policy)
	if err != nil {
		t.Fatal(err)
	}
	before := map[string]os.FileInfo{}
	for name, key := range keys {
		file := filepath.Join(dir, "keys", name+".ed25519")
		if trustRead(t, file) != key+"\n" {
			t.Fatal("noncanonical key")
		}
		before[file], err = os.Lstat(file)
		if err != nil {
			t.Fatal(err)
		}
	}
	before[policy], err = os.Lstat(policy)
	if err != nil {
		t.Fatal(err)
	}
	for pass := range 2 {
		if pass == 1 {
			preserved := checkTrust(t, dir, runTrust(t, 0, args...))
			for name, key := range keys {
				if preserved[name] != key {
					t.Fatal("key rotated", name)
				}
			}
			for path, st := range before {
				now, err := os.Lstat(path)
				if err != nil || !os.SameFile(st, now) {
					t.Fatal("replaced trust material", path)
				}
			}
		}
		installed := filepath.Join(runners, pcRunnerFile)
		trustMode(t, installed, 0600)
		if trustRead(t, installed) != trustRead(t, filepath.Join("scripts", pcRunnerFile)) {
			t.Fatal("PC snapshot mismatch")
		}
		for _, route := range reviewRoutes {
			for _, role := range []string{"router", "formalist", "a_star", "editor", "drafter"} {
				file := filepath.Join(runners, "pc-"+role+"-"+route.family)
				trustMode(t, file, 0700)
				shim := trustRead(t, file)
				if !strings.Contains(shim, "'--role' '"+role+"'") || !strings.Contains(shim, installed) || strings.Contains(shim, "--template") {
					t.Fatal("unsafe PC shim", role)
				}
				if pass == 0 {
					if err := os.Remove(file); err != nil {
						t.Fatal(err)
					}
				}
			}
		}
		if pass == 0 {
			if err := os.Remove(installed); err != nil {
				t.Fatal(err)
			}
		}
	}
	for _, family := range []string{"google", "deepseek"} {
		t.Run(family, func(t *testing.T) {
			expectInstalledFamily(t, home, family)
			verifyInstalledPC(t, runners, p, family)
		})
	}
}

func verifyInstalledPC(t *testing.T, runners string, p novelty.Policy, family string) {
	hash := func(s string) string { return fmt.Sprintf("%x", sha256.Sum256([]byte(s))) }
	run := func(role string, bindings any, files map[string][]byte, env any) (string, string) {
		t.Helper()
		input, err := novelty.Canonical(map[string]any{"bindings": bindings, "task": "Review the mathematical evidence.", "evidence": files})
		if err != nil {
			t.Fatal(err)
		}
		out, err := novelty.RunCommand(t.Context(), runners, filepath.Join(runners, "pc-"+role+"-"+family), nil, input, nil)
		if err != nil {
			t.Fatal("installed PC shim", role, err)
		}
		var result struct {
			Envelope   any    `json:"envelope"`
			Report     string `json:"report"`
			Structured string `json:"structured"`
		}
		result.Envelope = env
		if err := novelty.Decode(out, &result); err != nil {
			t.Fatal(err)
		}
		return result.Report, result.Structured
	}
	files := map[string][]byte{"06_paper/proof_profile.json": []byte("{}")}
	var router paper.ModeDecisionEnvelope
	report, structured := run("router", map[string]string{"venue_profile": "formal-math", "proof_profile_sha256": hash("{}")}, files, &router)
	if router.Decision.Family != family || p.ModelToFamily(router.Decision.Model) != family || router.Decision.Rationale != report ||
		!novelty.VerifyV3(p, novelty.V3ModeDecision, router.Decision, router.Signature) || paper.ValidateModeDecision(router.Decision) != nil {
		t.Fatal("invalid router signature")
	}
	raw, err := novelty.Canonical(router.Decision)
	if err != nil || string(raw) != structured {
		t.Fatal("wrong router payload")
	}
	for _, path := range []string{"01_intake/Challenge.lean", "01_intake/source_extracts.md", "07_referee/DEFENSE_RU.md", "06_paper/explorer/draft.html", "06_paper/paper.tex", "06_paper/paper.pdf", "06_paper/references.bib", "06_paper/mode_decision.json", "06_paper/claim_map.json", "06_paper/table_metrics.json", "06_paper/bib_verification.json", "06_paper/contour0_receipt.json"} {
		files[path] = []byte("{}")
	}
	files["05_verify/audit-receipt.json"] = []byte(`{"solution_files":[]}`)
	files["06_paper/build_meta.json"] = []byte(`{"figure_inputs":[]}`)
	files["06_paper/pdf_visual_lint.json"] = []byte(`{"pages":[]}`)
	h := hash("{}")
	bindings := paper.ReviewBindingsV2{RunID: "test", Round: 1, VenueProfile: "formal-math", ChallengeSHA256: h, PaperTeXSHA256: h, ReferencesBibSHA256: h, PaperPDFSHA256: h, ClaimMapSHA256: h, TableMetricsSHA256: h, DefenseRUSHA256: h, SourceExtractsSHA256: h, ProofProfileSHA256: h, ModeDecisionSHA256: h, BibVerificationSHA256: h, ExplorerDraftSHA256: h, Contour0ReceiptSHA256: h, AuditReceiptSHA256: hash(string(files["05_verify/audit-receipt.json"])), BuildMetaSHA256: hash(string(files["06_paper/build_meta.json"])), PDFVisualLintSHA256: hash(string(files["06_paper/pdf_visual_lint.json"]))}
	var review paper.PCReviewEnvelope
	report, structured = run("editor", bindings, files, &review)
	if review.Family != family || p.ModelToFamily(review.Model) != family || review.Bindings != bindings ||
		review.ReportSHA256 != hash(report) || review.StructuredOutputSHA256 != hash(structured) || !novelty.VerifyV3(p, novelty.V3PCReview, review, review.Signature) {
		t.Fatal("policy did not authenticate installed PC shim")
	}
	files["04_proof/citations_trace.json"] = []byte(`{"entries":[]}`)
	bindings.CitationsTraceSHA256 = hash(string(files["04_proof/citations_trace.json"]))
	review = paper.PCReviewEnvelope{}
	run("editor", bindings, files, &review)
	if review.Bindings != bindings || !novelty.VerifyV3(p, novelty.V3PCReview, review, review.Signature) {
		t.Fatal("PC runner did not sign the proof citation binding")
	}
	for _, field := range []*string{&review.ReportSHA256, &review.StructuredOutputSHA256, &review.Bindings.CitationsTraceSHA256} {
		saved := *field
		*field = hash("changed")
		if novelty.VerifyV3(p, novelty.V3PCReview, review, review.Signature) {
			t.Fatal("unsigned digest")
		}
		*field = saved
	}
}

func TestTrustProofInstallAndOfflineIndex(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	fixtureRunner(t, home)
	trust := filepath.Join(home, "trust")
	args := trustArgs(trust, filepath.Join(home, "templates"))
	keys := checkTrust(t, trust, runTrust(t, 0, args...))
	if _, err := os.Stat(filepath.Join(trust, "mathlib-index")); !os.IsNotExist(err) {
		t.Fatal("index created without pinned Mathlib")
	}
	lean := filepath.Join(home, "verification/lean")
	elan := filepath.Join(home, ".elan")
	t.Setenv("ELAN_HOME", elan)
	for path, body := range map[string]string{
		filepath.Join(lean, "lean-toolchain"):                                        "test/lean:v1\n",
		filepath.Join(elan, "toolchains/test--lean---v1/src/lean/Init/Prelude.lean"): "def identity (n : Nat) : Nat := n\n",
		filepath.Join(lean, ".lake/packages/mathlib/Mathlib/A.lean"):                 "def alpha (xs : List Nat) : Nat := 0\n",
		filepath.Join(lean, ".lake/packages/mathlib/Mathlib/A/B.lean"):               "def beta (xs : List Nat) : Nat := 0\n",
	} {
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkg := filepath.Join(lean, ".lake/packages/mathlib")
	gitEnv := append(os.Environ(), "GIT_CONFIG_NOSYSTEM=1", "GIT_CONFIG_GLOBAL=/dev/null",
		"GIT_AUTHOR_NAME=fixture", "GIT_AUTHOR_EMAIL=fixture@localhost",
		"GIT_COMMITTER_NAME=fixture", "GIT_COMMITTER_EMAIL=fixture@localhost")
	gitRun := func(args ...string) string {
		t.Helper()
		cmd := exec.Command("git", append([]string{"-C", pkg}, args...)...)
		cmd.Env = gitEnv
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("git %v: %v %s", args, err, out)
		}
		return strings.TrimSpace(string(out))
	}
	gitRun("init", "-q")
	gitRun("add", "Mathlib")
	gitRun("commit", "-q", "-m", "fixture")
	rev := gitRun("rev-parse", "HEAD")
	if err := os.WriteFile(filepath.Join(lean, "lake-manifest.json"),
		[]byte(`{"packages":[{"name":"mathlib","rev":"`+rev+`"}]}`), 0600); err != nil {
		t.Fatal(err)
	}
	args = append(args, "--lean-root", lean)
	owner := filepath.Join(trust, "keys", "owner.ed25519")
	if err := os.Rename(owner, owner+".missing"); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
	if _, err := os.Lstat(filepath.Join(trust, "mathlib-index")); !os.IsNotExist(err) {
		t.Fatal("indexed Mathlib before rejecting incomplete trust material")
	}
	if err := os.Rename(owner+".missing", owner); err != nil {
		t.Fatal(err)
	}
	preserved := checkTrust(t, trust, runTrust(t, 0, args...))
	for name, key := range keys {
		if preserved[name] != key {
			t.Fatal("rotated", name)
		}
	}
	hits, err := proof.LoogleLocal(t.Context(), trust, lean, "List Nat → Nat", 10)
	if err != nil || len(hits) == 0 {
		t.Fatal("offline index unusable", err)
	}
	across := []string{}
	for len(across) < 2 {
		h, herr := proof.LoogleLocal(t.Context(), trust, lean, "List Nat → Nat", 10)
		if herr != nil {
			t.Fatal("offline index unusable", herr)
		}
		_ = h
		across = append(across, "ok")
		runTrust(t, 0, args...)
	}
	if again, err := proof.LoogleLocal(t.Context(), trust, lean, "List Nat → Nat", 10); err != nil || len(again) == 0 ||
		!slices.Equal(hits, again) {
		t.Fatal("reinstall changed deterministic offline index", err, again, hits)
	}
	for _, name := range []string{proofRunnerFile, lspRunnerFile} {
		path := filepath.Join(trust, "runners", name)
		trustMode(t, path, 0600)
		if trustRead(t, path) != trustRead(t, filepath.Join("scripts", name)) {
			t.Fatal("wrong runner snapshot", name)
		}
	}
	shims, err := filepath.Glob(filepath.Join(trust, "runners", "proof-*"))
	if err != nil || len(shims) != 15 {
		t.Fatal("wrong proof runner inventory", err)
	}
	for _, family := range []string{"google", "openai", "deepseek"} {
		for _, role := range []string{"strategist", "formalizer", "critic", "simplify-finder", "simplify-editor"} {
			name := filepath.Join(trust, "runners", "proof-"+role+"-"+family)
			trustMode(t, name, 0700)
			body := trustRead(t, name)
			if !strings.Contains(body, proofRunnerFile) || !strings.Contains(body, "'--role' '"+role+"'") || !strings.Contains(body, "'--family' '"+family+"'") {
				t.Fatal("wrong proof route", name)
			}
		}
	}
	if err := os.WriteFile(filepath.Join(pkg, ".git/HEAD"), []byte(strings.Repeat("e", 40)), 0600); err != nil {
		t.Fatal(err)
	}
	runTrust(t, 2, args...)
}

func TestInstalledSimplifyRunner(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	fixtureRunner(t, home)
	dir, bin := filepath.Join(home, "trust"), filepath.Join(home, "core")
	const core = `#!/usr/bin/python3 -B
import json,os,pathlib,re,socket,sys
home=pathlib.Path(os.environ['HOME'])
cmd=sys.argv[1]
if cmd=='Autoresearcher':
    evidence=pathlib.Path(sys.argv[sys.argv.index('--cwd')+1])
    role=json.loads((evidence/'input.json').read_bytes())['role']
    (home/'role').write_text(role)
    sock=next(a for a in sys.argv if a.endswith('/ar-tools.sock') and a!='/run/ar-tools.sock')
    with socket.socket(socket.AF_UNIX) as client:
        client.connect(sock)
        client.sendall(b'{"tool":"not_allowed","arguments":{}}\n')
        if json.loads(client.recv(4096))['error']!='tool_not_allowed': sys.exit(1)
    if role=='simplify-finder':
        if '--bind-fd' in sys.argv or not (evidence/'Solution/Main.lean').exists(): sys.exit(1)
    else:
        rw=pathlib.Path(next(a for a in sys.argv if a.endswith('/.simplify_work/Solution')))
        if not (evidence/'findings.json').exists(): sys.exit(1)
        (rw/'Main.lean').write_text('theorem x : True := trivial\n')
elif cmd=='keep': print('{"keep":false}')
elif cmd=='wait': print('{"ended":true,"status":"idle","reason":"status"}')
elif cmd=='send':
    (home/'nonce').write_text(re.search(r'nonce=([a-f0-9]{32})',sys.argv[-1]).group(1))
    print('{"started":true,"wait":{"ended":true,"status":"done","reason":"status"}}')
elif cmd=='read':
    nonce=(home/'nonce').read_text()
    data={'findings_applied':['p1']} if (home/'role').read_text()=='simplify-editor' else {'schema_version':'ar.simplify_findings.v1','findings':[]}
    payload=json.dumps(dict(structured_json=data,summary_md='Checked.'))
    print(json.dumps(dict(complete=True,text=f'BEGIN-{nonce}\n{payload}\nEND-{nonce}')))
elif cmd not in ('kill','rm'): sys.exit(1)
`
	mustOK := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	mustOK(os.WriteFile(bin, []byte(core), 0700))
	runTrust(t, 0, "trust-init", "--dir", dir, "--hc-space-bin", bin, "--hc-bin", bin, "--bwrap-bin", "/bin/false")
	budget, err := proof.NewBudgetAtDir(t.TempDir())
	mustOK(err)
	defer budget.Close()
	opts := proof.SimplifyOptions{RunDir: t.TempDir(), TrustDir: dir}
	work := filepath.Join(opts.RunDir, "04_proof/.simplify_work")
	mustOK(os.MkdirAll(work, 0700))
	run := installedSimplifyRunner(opts, budget)
	turn := proof.SimplifyTurn{ControllerTabID: "simplify-finder-fixture", RunID: "proof-test", Role: "simplify-finder", Family: "google", Pass: 1, TargetDecl: "x", EvidenceFiles: map[string][]byte{"Challenge.lean": []byte("def x : Prop := True\n"), "Solution/Main.lean": []byte("theorem x : True := by trivial\n")}}
	data, err := run(t.Context(), turn)
	mustOK(err)
	mustOK(proof.Decode(data, &proof.SimplifyFindings{}))
	turn.Role, turn.Family, turn.ControllerTabID = "simplify-editor", "openai", "simplify-editor-fixture"
	turn.RWDir = filepath.Join(work, "pass1/Solution")
	mustOK(os.MkdirAll(turn.RWDir, 0700))
	file := filepath.Join(turn.RWDir, "Main.lean")
	mustOK(os.WriteFile(file, turn.EvidenceFiles["Solution/Main.lean"], 0600))
	delete(turn.EvidenceFiles, "Solution/Main.lean")
	turn.Solution, err = proof.PinDir(turn.RWDir)
	mustOK(err)
	defer turn.Solution.Close()
	data, err = run(t.Context(), turn)
	mustOK(err)
	mustOK(turn.Solution.Verify())
	if string(data) != `{"findings_applied":["p1"]}` || trustRead(t, file) != "theorem x : True := trivial\n" {
		t.Fatal("editor response or pinned tree not harvested")
	}
}

func runInstalledShim(t *testing.T, home, runners string) {
	t.Helper()
	input := []byte(`{"public_search_terms":["selection"],"evidence":[]}`)
	for family, model := range map[string]string{"google": "gemini-4-neon", "deepseek": "deepseek-v4.1-flash"} {
		expectInstalledFamily(t, home, family)
		out, err := novelty.RunCommand(t.Context(), runners, filepath.Join(runners, "redteam-"+family), nil, input, nil)
		var result struct {
			Model   string   `json:"served_model"`
			Verdict string   `json:"verdict"`
			Summary string   `json:"summary"`
			URLs    []string `json:"killed_by_urls"`
		}
		if err != nil || novelty.Decode(out, &result) != nil || result.Model != model || result.Verdict != "INCONCLUSIVE" {
			t.Fatalf("%s shim failed under novelty.RunCommand: %v", family, err)
		}
	}
}
