package proof

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"regexp"
	"strings"
	"syscall"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

const (
	vaultDir           = "lemma_vault"
	vaultIndexSchema   = "ar.lemma_vault.v1"
	vaultReceiptSchema = "ar.lemma_receipt.v1"
	vaultNamespace     = "Solution.Vault."
)

var vaultDecl = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$`)

type VaultIndex struct {
	SchemaVersion string       `json:"schema_version"`
	Entries       []VaultEntry `json:"entries"`
}
type VaultEntry struct {
	Slug               string `json:"slug"`
	OriginalSlug       string `json:"original_slug"`
	BranchID           string `json:"branch_id"`
	Decl               string `json:"decl"`
	OriginalSHA256     string `json:"original_sha256"`
	SourceSHA256       string `json:"source_sha256"`
	ExpectedTypeSHA256 string `json:"expected_type_sha256"`
	ReceiptSHA256      string `json:"receipt_sha256"`
}

func (e VaultEntry) receiptName() string {
	return "receipts/" + e.Slug + "-" + e.SourceSHA256[:8] + ".json"
}

type VaultReceipt struct {
	SchemaVersion      string           `json:"schema_version"`
	ExpectedTypeSHA256 string           `json:"expected_type_sha256"`
	Audit              verifier.Receipt `json:"audit"`
}

// ExpectedType is supplied by the controller from the planned obligation,
// never extracted from the theorem being checked. Options binds the original
// Challenge. The source is always harvested through the pinned branch.
type VaultCandidate struct {
	BranchID, Slug, Decl string
	ExpectedType         []byte
	Options              verifier.Options
}

type vaultLock struct {
	*PinnedDir
	lock *os.File
}

func (v *vaultLock) Close() error { return errors.Join(v.lock.Close(), v.PinnedDir.Close()) }

func lockVault(stage *PinnedDir, write bool) (*vaultLock, error) {
	d, err := stage.subdir(vaultDir, write)
	if err != nil {
		return nil, err
	}
	flags, how := os.O_RDONLY, syscall.LOCK_SH
	if write {
		flags, how = os.O_CREATE|os.O_RDWR, syscall.LOCK_EX
	}
	f, err := lockFile(d, ".vault.lock", flags, how)
	if err != nil {
		d.Close()
		return nil, err
	}
	return &vaultLock{d, f}, nil
}

func (idx VaultIndex) Validate() error {
	if idx.SchemaVersion != vaultIndexSchema {
		return ErrInvalid
	}
	slugs, decls := map[string]bool{}, map[string]bool{}
	for _, e := range idx.Entries {
		if slugs[e.Slug] || decls[e.Decl] || !slugPattern.MatchString(e.OriginalSlug) || !branchPattern.MatchString(e.BranchID) {
			return ErrInvalid
		}
		if !hashes(e.OriginalSHA256, e.SourceSHA256, e.ExpectedTypeSHA256, e.ReceiptSHA256) {
			return ErrInvalid
		}
		if e.Slug == e.OriginalSlug && e.OriginalSHA256 != e.SourceSHA256 {
			return ErrInvalid
		}
		if e.Slug != e.OriginalSlug && e.Slug != e.OriginalSlug+"_"+e.OriginalSHA256[:8] {
			return ErrInvalid
		}
		if !vaultDecl.MatchString(e.Decl) || !strings.HasPrefix(e.Decl, vaultNamespace+e.Slug+".") {
			return ErrInvalid
		}
		slugs[e.Slug], decls[e.Decl] = true, true
	}
	return nil
}

func standardAxioms(axioms []string) bool {
	for _, ax := range axioms {
		if !oneOf(ax, "propext", "Classical.choice", "Quot.sound") {
			return false
		}
	}
	return unique(axioms)
}

func (e VaultEntry) matches(r verifier.Receipt) bool {
	if r.SchemaVersion != "ar-v6.helper-audit.v1" || r.Status != "verified" || r.FailureCode != "" || r.Outcome != "" || !hashes(r.ChallengeSHA256) {
		return false
	}
	if !r.ComparatorPass || !r.LeancheckerPass || !r.SandboxEnforced || r.SandboxBackend != "bwrap-unshare-net" || r.SorryCount != 0 || !standardAxioms(r.Axioms) {
		return false
	}
	return r.TargetDecl == e.Decl && r.ResolvedProofDecl == e.Decl && r.ResolvedGoalDecl == "V6Expected" && len(r.SolutionFiles) == 1 &&
		r.SolutionFiles[0].SHA256 == e.SourceSHA256 && r.SolutionFiles[0].Path == "Solution/Vault/"+e.Slug+".lean"
}

func (v *vaultLock) loadEntry(e VaultEntry, challenge string) ([]byte, error) {
	src, err := v.ReadFile(e.Slug+".lean", maxArtifact)
	if err != nil || digest(src) != e.SourceSHA256 {
		return nil, fmt.Errorf("%w: vault source", ErrInvalid)
	}
	raw, err := v.ReadFile(e.receiptName(), maxArtifact)
	var rec VaultReceipt
	if err != nil || digest(raw) != e.ReceiptSHA256 || novelty.Decode(raw, &rec) != nil || rec.SchemaVersion != vaultReceiptSchema || rec.ExpectedTypeSHA256 != e.ExpectedTypeSHA256 {
		return nil, fmt.Errorf("%w: vault receipt", ErrInvalid)
	}
	if !e.matches(rec.Audit) || challenge != "" && rec.Audit.ChallengeSHA256 != challenge {
		return nil, fmt.Errorf("%w: helper audit", ErrInvalid)
	}
	return src, nil
}

func (v *vaultLock) index() (VaultIndex, error) {
	var idx VaultIndex
	raw, err := v.ReadFile("index.json", maxArtifact)
	if err != nil {
		return idx, err
	}
	err = Decode(raw, &idx)
	return idx, err
}

func (v *vaultLock) publishIndex(idx VaultIndex) error {
	if err := idx.Validate(); err != nil {
		return err
	}
	raw, err := novelty.Canonical(idx)
	if err != nil {
		return err
	}
	if err = v.checkFile(v.lock, ".vault.lock"); err != nil {
		return err
	}
	return v.WriteAtomic("index.json", raw)
}

func InitVault(runRoot string) error {
	stage, err := openStage(runRoot, true)
	if err != nil {
		return err
	}
	defer stage.Close()
	v, err := lockVault(stage, true)
	if err != nil {
		return err
	}
	defer v.Close()
	if _, err = v.index(); !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	return v.publishIndex(VaultIndex{SchemaVersion: vaultIndexSchema, Entries: []VaultEntry{}})
}

// VerifyVault follows only index-bound names, verifying every receipt and
// immutable module against the same authenticated Challenge.
func VerifyVault(runRoot, challengeSHA256 string) (VaultIndex, error) {
	stage, err := openStage(runRoot, false)
	if err != nil {
		return VaultIndex{}, err
	}
	defer stage.Close()
	idx, _, err := verifiedIndex(stage, challengeSHA256)
	return idx, err
}

// Hash and verify the same index bytes under one lock, not a second lookup
// through an independently resolved run path.
func verifiedIndex(stage *PinnedDir, challenge string) (VaultIndex, string, error) {
	if !hashes(challenge) {
		return VaultIndex{}, "", ErrInvalid
	}
	v, err := lockVault(stage, false)
	if err != nil {
		return VaultIndex{}, "", err
	}
	defer v.Close()
	raw, err := v.ReadFile("index.json", maxArtifact)
	if err != nil {
		return VaultIndex{}, "", err
	}
	var idx VaultIndex
	if err = Decode(raw, &idx); err != nil {
		return VaultIndex{}, "", err
	}
	for _, e := range idx.Entries {
		if _, err = v.loadEntry(e, challenge); err != nil {
			return VaultIndex{}, "", err
		}
	}
	if err = v.checkFile(v.lock, ".vault.lock"); err != nil {
		return VaultIndex{}, "", err
	}
	return idx, digest(raw), nil
}

// Rewrite whole qualified-name prefixes only. Refuse ambiguous rewrites in
// strings/comments rather than silently changing a proposition's literals.
func rewriteNamespace(source []byte, old, new string) ([]byte, error) {
	if old == new {
		return source, nil
	}
	prefix := vaultNamespace + old
	pattern := regexp.MustCompile(`(^|[^\pL\pN_'.])` + regexp.QuoteMeta(prefix) + `($|[^\pL\pN_'])`)
	code := verifier.StripLeanCommentsAndStrings(string(source))
	matches := pattern.FindAllIndex(source, -1)
	if len(matches) == 0 || len(matches) != len(pattern.FindAllStringIndex(code, -1)) {
		return nil, ErrInvalid
	}
	return pattern.ReplaceAll(source, []byte("${1}"+vaultNamespace+new+"${2}")), nil
}

func (c VaultCandidate) allocate(idx VaultIndex, src []byte) (VaultEntry, []byte, bool, error) {
	e := VaultEntry{Slug: c.Slug, OriginalSlug: c.Slug, BranchID: c.BranchID, Decl: c.Decl, OriginalSHA256: digest(src), ExpectedTypeSHA256: digest(c.ExpectedType)}
	for _, prior := range idx.Entries {
		if e.OriginalSHA256 == prior.OriginalSHA256 || e.OriginalSHA256 == prior.SourceSHA256 {
			decl := strings.Replace(c.Decl, vaultNamespace+c.Slug+".", vaultNamespace+prior.Slug+".", 1)
			if !oneOf(c.Slug, prior.Slug, prior.OriginalSlug) || prior.ExpectedTypeSHA256 != e.ExpectedTypeSHA256 || prior.Decl != decl {
				return VaultEntry{}, nil, false, ErrInvalid
			}
			return prior, nil, false, nil
		}
		if prior.Slug == c.Slug {
			e.Slug = c.Slug + "_" + e.OriginalSHA256[:8]
		}
	}
	e.Decl = strings.Replace(c.Decl, vaultNamespace+c.Slug+".", vaultNamespace+e.Slug+".", 1)
	for _, prior := range idx.Entries {
		if prior.Slug == e.Slug || prior.Decl == e.Decl {
			return VaultEntry{}, nil, false, fmt.Errorf("%w: vault collision", ErrInvalid)
		}
	}
	src, err := rewriteNamespace(src, c.Slug, e.Slug)
	if err != nil {
		return VaultEntry{}, nil, false, err
	}
	e.SourceSHA256 = digest(src)
	return e, src, true, nil
}

type helperCheck func(context.Context, verifier.HelperOptions) (verifier.Receipt, error)

// HarvestVault returns newCredit only for the first committed occurrence.
// The scheduler invokes it sequentially in branch ID order at the barrier.
func HarvestVault(ctx context.Context, runRoot string, budget *Budget, c VaultCandidate) (entry VaultEntry, newCredit bool, err error) {
	return harvest(ctx, runRoot, budget, c, verifier.VerifyHelper)
}

func harvest(ctx context.Context, runRoot string, b *Budget, c VaultCandidate, check helperCheck) (VaultEntry, bool, error) {
	if !branchPattern.MatchString(c.BranchID) || !slugPattern.MatchString(c.Slug) || !vaultDecl.MatchString(c.Decl) || !strings.HasPrefix(c.Decl, vaultNamespace+c.Slug+".") || len(c.ExpectedType) == 0 || b == nil {
		return VaultEntry{}, false, ErrInvalid
	}
	stage, err := openStage(runRoot, false)
	if err != nil {
		return VaultEntry{}, false, err
	}
	defer stage.Close()
	v, err := lockVault(stage, true)
	if err != nil {
		return VaultEntry{}, false, err
	}
	defer v.Close()
	idx, err := v.index()
	if err != nil {
		return VaultEntry{}, false, err
	}
	branch, err := stage.subdir(".branches/"+c.BranchID+"/Solution/Vault", false)
	if err != nil {
		return VaultEntry{}, false, err
	}
	defer branch.Close()
	name := c.Slug + ".lean"
	f, err := branch.openRegular(name, os.O_RDONLY, 0)
	if err != nil {
		return VaultEntry{}, false, err
	}
	defer f.Close()
	src, err := branch.readOpen(f, name, maxArtifact)
	if err != nil {
		return VaultEntry{}, false, err
	}
	e, frozen, fresh, err := c.allocate(idx, src)
	if err != nil {
		return VaultEntry{}, false, err
	}
	if !fresh {
		_, err = v.loadEntry(e, "")
		return e, false, err
	}
	lease, err := b.AcquireBatch(ctx)
	if err != nil {
		return VaultEntry{}, false, err
	}
	audit, err := check(ctx, verifier.HelperOptions{Options: c.Options, Slug: e.Slug, Decl: e.Decl, Source: frozen, ExpectedType: c.ExpectedType})
	if err = errors.Join(err, lease.Close(), ctx.Err()); err != nil {
		return VaultEntry{}, false, err
	}
	after, err := branch.readOpen(f, name, maxArtifact)
	if err != nil || digest(after) != e.OriginalSHA256 || digest(frozen) != e.SourceSHA256 || digest(c.ExpectedType) != e.ExpectedTypeSHA256 || !e.matches(audit) {
		return VaultEntry{}, false, ErrInvalid
	}
	return v.store(idx, e, frozen, audit)
}

func (v *vaultLock) store(idx VaultIndex, e VaultEntry, src []byte, audit verifier.Receipt) (VaultEntry, bool, error) {
	raw, err := novelty.Canonical(VaultReceipt{vaultReceiptSchema, e.ExpectedTypeSHA256, audit})
	if err != nil {
		return VaultEntry{}, false, err
	}
	e.ReceiptSHA256 = digest(raw)
	if err = v.publish(e.Slug+".lean", src, 0444, true); err != nil {
		return VaultEntry{}, false, err
	}
	if err = v.publish(e.receiptName(), raw, 0444, true); err != nil {
		return VaultEntry{}, false, err
	}
	idx.Entries = append(idx.Entries, e)
	if err = v.publishIndex(idx); err != nil {
		return VaultEntry{}, false, err
	}
	return e, true, nil
}

// VendorVaultIntoBranch copies bytes, never links. An existing conflicting
// file is a branch error, not permission to overwrite a worker's theorem.
func VendorVaultIntoBranch(runRoot, branchID string) error {
	if !branchPattern.MatchString(branchID) {
		return ErrUnsafePath
	}
	stage, err := openStage(runRoot, false)
	if err != nil {
		return err
	}
	defer stage.Close()
	v, err := lockVault(stage, false)
	if err != nil {
		return err
	}
	defer v.Close()
	idx, err := v.index()
	if err != nil {
		return err
	}
	dest, err := stage.subdir(".branches/"+branchID+"/Solution/Vault", true)
	if err != nil {
		return err
	}
	defer dest.Close()
	for _, e := range idx.Entries {
		src, err := v.loadEntry(e, "")
		if err != nil {
			return err
		}
		name := e.Slug + ".lean"
		prior, err := dest.ReadFile(name, maxArtifact)
		if errors.Is(err, fs.ErrNotExist) {
			if err = dest.publish(name, src, 0444, true); err != nil {
				return err
			}
		} else if err != nil || !bytes.Equal(prior, src) {
			return fmt.Errorf("%w: branch module conflict", ErrInvalid)
		}
	}
	return dest.Verify()
}
