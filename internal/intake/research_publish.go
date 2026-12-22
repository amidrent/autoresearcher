package intake

import (
	"bytes"
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"slices"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/paper"
)

func (r *research) mutable() error {
	if err := r.pin.Verify(); err != nil {
		return ErrImmutableRunDir
	}
	// Only Stage 2 may already exist: it can supply hints. Never rewrite an
	// admission, in-flight proof, archive, hand-written extract or draft.
	for _, stage := range postIntakeStages[1:] {
		if _, err := os.Lstat(filepath.Join(r.opts.RunDir, stage)); !errors.Is(err, fs.ErrNotExist) {
			return ErrImmutableRunDir
		}
	}
	manifest, err := r.pin.ReadFile(evidence.Path, evidence.MaxManifest)
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return ErrImmutableRunDir
	}
	md, err := r.pin.ReadFile(admission.ExtractsPath, evidence.MaxBytes)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	if err != nil || len(manifest) == 0 || !bytes.HasPrefix(md, []byte(evidence.Header)) {
		return ErrImmutableRunDir
	}
	return nil
}

func checkBindings(m evidence.Manifest, markdown []byte) error {
	bindings, err := paper.ParseSourceExtracts(markdown)
	if err != nil {
		return evidence.ErrInvalid
	}
	for _, src := range m.Sources {
		if src.CanonicalID == "" {
			continue
		}
		b, ok := bindings[src.CanonicalID]
		if !ok || b.SourcePDFSHA256 != src.SourcePDFSHA256 || !slices.Equal(b.VerifiedPages, src.VerifiedPages) {
			return evidence.ErrInvalid
		}
		delete(bindings, src.CanonicalID)
	}
	if len(bindings) != 0 {
		return evidence.ErrInvalid
	}
	return nil
}

func (r *research) writeOnce(path string, data []byte) error {
	old, err := r.pin.ReadFile(path, int64(len(data)))
	if errors.Is(err, fs.ErrNotExist) {
		return r.pin.WriteImmutable(path, data)
	}
	if err != nil || !bytes.Equal(old, data) {
		return ErrImmutableRunDir
	}
	return nil
}

func (r *research) publish() error {
	m := &r.report.Manifest
	md := m.Markdown()
	m.SourceExtractsSHA256 = sha256Hex(md)
	raw, err := novelty.Canonical(m)
	if err != nil || r.creds.ContainsSecret(string(raw)) || r.creds.ContainsSecret(string(md)) {
		return evidence.ErrInvalid
	}
	raw = append(raw, '\n')
	if err := evidence.Check(r.problem, raw, md); err != nil {
		return err
	}
	if err := checkBindings(*m, md); err != nil {
		return err
	}
	root, err := os.OpenRoot(r.opts.RunDir)
	if err != nil {
		return err
	}
	defer root.Close()
	unlock, err := lockRunDir(root)
	if err != nil {
		return err
	}
	defer unlock()
	if err := r.mutable(); err != nil {
		return err
	}
	problem, err := r.pin.ReadFile(admission.ProblemPath, 4<<20)
	if err != nil || !bytes.Equal(problem, r.problem) {
		return inputErrorf("problem changed during intake")
	}
	seed, err := r.clearance()
	if err != nil || (seed != nil || m.ClearanceSHA256 != "") && sha256Hex(seed) != m.ClearanceSHA256 {
		return inputErrorf("novelty clearance changed during intake")
	}
	// Publish the manifest first. An interruption cannot expose an unbound
	// summary, and an identical replay can finish the interrupted publication.
	if err := r.writeOnce(evidence.Path, raw); err != nil {
		return err
	}
	return r.writeOnce(admission.ExtractsPath, md)
}
