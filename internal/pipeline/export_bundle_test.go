package pipeline

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/paper"
)

func exportCheck(f *runfixture.Run) CheckOptions {
	// A caller cannot lower the export gate by requesting an earlier stage.
	return CheckOptions{RunDir: f.Dir, PolicyPath: f.K.Config.PolicyPath, ThroughStage: 1}
}

func TestVerifiedExportBundle(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name, want string
		rounds     []roundCase
	}{
		{"direct", paper.ReadyForArXiv, []roundCase{{}}},
		{"archive", paper.ArchiveOnly, []roundCase{{archive: true}}},
		{"owner archive", paper.ArchiveOnly, []roundCase{{fatal: "novelty", terminal: paper.ArchiveOnly}}},
		{"owner ready", paper.ReadyForArXiv, []roundCase{{revise: 3, terminal: paper.ReadyForArXiv}}},
		{"rebuttal", paper.ReadyForArXiv, []roundCase{{revise: 1}, {extra: `$x^2$`}}},
		{"continuation", paper.ReadyForArXiv, []roundCase{{fatal: "significance"}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := v3Fixture(t, tc.rounds...)
			lock := f.Path(proofDir + "/.run_mutation.lock")
			must(t, os.Remove(lock))
			opts := exportCheck(f)
			if tc.name == "archive" {
				past := time.Now().UTC().Add(-48 * time.Hour).Format(time.RFC3339)
				f.B.Sweep.CheckedAt, f.B.Vote.CheckedAt = past, past
				f.K.Sign(&f.B)
				testkeys.Write(t, f.Path(admission.ClearancePath), f.B)
				rejectExport(t, opts)
				opts.ArchiveManifest = archive(t, f, f.P.TargetDecl)
			}
			got, err := LoadVerifiedExportBundle(t.Context(), opts)
			must(t, err)
			assertAbsent(t, lock)
			dir := roundDir(len(tc.rounds)) + "snapshot/"
			tex, refs := load(t, f.Path(dir+"paper.tex")), load(t, f.Path(dir+"references.bib"))
			fig := "figure_inputs/diagram.pdf"
			if got.RunID != f.P.RunID || got.EffectiveVerdict != tc.want || got.FinalRound != len(tc.rounds) ||
				got.DecisionSHA256 != digest(load(t, f.Path(decisionPath))) || got.BuildMetaSHA256 != digest(load(t, f.Path(dir+"build_meta.json"))) ||
				got.PaperTeXSHA256 != digest(tex) || !bytes.Equal(got.PaperTeX, tex) || !bytes.Equal(got.ReferencesBib, refs) ||
				len(got.Figures) != 1 || !bytes.Equal(got.Figures[fig], load(t, f.Path(dir+fig))) {
				t.Fatalf("wrong export for %s, round %d: %s", got.RunID, got.FinalRound, got.EffectiveVerdict)
			}
			f.Put(t, dir+"paper.tex", []byte("changed after handoff"))
			if !bytes.Equal(got.PaperTeX, tex) {
				t.Fatal("returned manuscript was not a snapshot")
			}
		})
	}
}

func rejectExport(t *testing.T, opts CheckOptions) {
	t.Helper()
	got, err := LoadVerifiedExportBundle(t.Context(), opts)
	if !errors.Is(err, ErrVerdictNotExportable) || got.RunID != "" || got.PaperTeX != nil || got.Figures != nil {
		t.Fatalf("expected closed rejection, got %q, %v", got.RunID, err)
	}
}

func TestExportRejectsUnapprovedHistory(t *testing.T) {
	t.Parallel()
	for name, tc := range map[string]roundCase{
		"revise":          {revise: 2},
		"fatal":           {revise: 3},
		"forged owner":    {revise: 3, terminal: paper.ReadyForArXiv, defect: "forged-owner"},
		"wrong target":    {fatal: "novelty", terminal: paper.ArchiveOnly, defect: "wrong-target"},
		"skipped contour": {fatal: "novelty", terminal: paper.ReadyForArXiv},
		"forbidden TeX":   {extra: `\input{other}`},
	} {
		t.Run(name, func(t *testing.T) {
			rejectExport(t, exportCheck(v3Fixture(t, tc)))
		})
	}
	// Even a correctly signed, mirrored REVISE must not count as approval.
	f := v3Fixture(t, roundCase{})
	d := artifact[paper.PCDecision](t, f, decisionPath)
	d.Outcome, d.Signature = "REVISE", nil
	d.Signature = v3Sign(t, f, novelty.V3PCDecision, d)
	for _, name := range []string{decisionPath, decisionFile(d.Sequence)} {
		f.Put(t, name, v3Bytes(t, d))
	}
	rejectExport(t, exportCheck(f))
	legacy := legacyComplete(t)
	opts := exportCheck(legacy)
	opts.ArchiveManifest = archive(t, legacy, legacy.P.TargetDecl)
	runCheck(t, legacy, 7, 0, opts.ArchiveManifest)
	rejectExport(t, opts)
}

func TestExportRejectsChangedEvidence(t *testing.T) {
	t.Parallel()
	const snap = v3Prefix + "snapshot/"
	f := v3Fixture(t, roundCase{})
	for _, path := range []string{admission.ChallengePath, admission.ClearancePath, admission.ReceiptPath, provenancePath, auditPath,
		texPath, v3References, v3Figure, decisionPath, snap + "paper.tex", snap + "references.bib", snap + "build_meta.json",
		snap + "figure_inputs/diagram.pdf", v3Prefix + "c1_review.json", v3Prefix + "round_receipt.json"} {
		t.Run(path, func(t *testing.T) {
			defer f.Put(t, path, load(t, f.Path(path)))
			f.Put(t, path, []byte("changed"))
			rejectExport(t, exportCheck(f))
		})
	}
	for _, path := range []string{"paper.tex", "references.bib", "figure_inputs/diagram.pdf"} {
		t.Run("alias/"+path, func(t *testing.T) {
			name := f.Path(snap + path)
			original := load(t, name)
			must(t, os.Remove(name))
			must(t, os.Symlink(f.Path("06_paper/"+path), name))
			rejectExport(t, exportCheck(f))
			must(t, os.Remove(name))
			f.Put(t, snap+path, original)
		})
	}
	_, err := LoadVerifiedExportBundle(t.Context(), exportCheck(f))
	must(t, err)
}

// Exercise the real command to cross the pipeline -> exporter package
// boundary without introducing an import cycle or a public fixture hook.
func TestExportDocxSealedCLI(t *testing.T) {
	f := v3Fixture(t, roundCase{extra: `Точная оценка $x^2+1$ и результат.`})
	lock := f.Path(proofDir + "/.run_mutation.lock")
	must(t, os.Remove(lock))
	dir := t.TempDir()
	bin, out := filepath.Join(dir, "autoresearcher"), filepath.Join(dir, "paper.docx")
	build := exec.CommandContext(t.Context(), "go", "build", "-mod=readonly", "-o", bin, "../../cmd/autoresearcher")
	if raw, err := build.CombinedOutput(); err != nil {
		t.Fatalf("build CLI: %v: %s", err, raw)
	}
	args := []string{"export-docx", "--run-dir", f.Dir, "--clearance-policy", f.K.Config.PolicyPath,
		"--archive-manifest", archive(t, f, f.P.TargetDecl), "--out", out, "--json"}
	unapproved := filepath.Join(dir, "unapproved")
	must(t, os.WriteFile(unapproved, []byte("not the release"), 0700))
	bad := append(args, "--pandoc-bin", unapproved, "--pandoc-sha256", digest(load(t, unapproved)))
	raw, err := exec.CommandContext(t.Context(), bin, bad...).CombinedOutput()
	if err == nil || !bytes.Contains(raw, []byte("unapproved pandoc SHA-256")) {
		t.Fatalf("matching flag authorized an unapproved executable: %v %s", err, raw)
	}
	assertAbsent(t, out)
	assertAbsent(t, lock)
	t.Run("real pandoc", func(t *testing.T) {
		if _, err := os.Stat("/usr/bin/pandoc"); errors.Is(err, os.ErrNotExist) {
			t.Skip("system pandoc absent in offline L1 image")
		} else {
			must(t, err)
		}
		raw, err := exec.CommandContext(t.Context(), bin, args...).CombinedOutput()
		if err != nil {
			t.Fatalf("sealed export: %v: %s", err, raw)
		}
		var r map[string]any
		must(t, json.Unmarshal(raw, &r))
		if len(r) != 16 || r["schema_version"] != "ar.export_docx.v1" || r["run_id"] != f.P.RunID ||
			r["effective_verdict"] != paper.ReadyForArXiv || r["decision_sha256"] != digest(load(t, f.Path(decisionPath))) ||
			r["docx_sha256"] != digest(load(t, out)) || r["run_dir_unchanged"] != true || r["omml_math_count"] != float64(1) ||
			r["bib_entry_count"] != float64(2) || r["unresolved_refs"] != float64(0) || r["cyrillic_preserved_words"] != float64(3) {
			t.Fatalf("unexpected export receipt: %s", raw)
		}
		assertAbsent(t, lock)
	})
}

func TestExportRejectsDraftAndBadArchive(t *testing.T) {
	f := v3Fixture(t, roundCase{})
	opts := exportCheck(f)
	opts.ArchiveManifest = archive(t, f, "another")
	rejectExport(t, opts)
	must(t, os.Remove(f.Path(decisionPath)))
	rejectExport(t, exportCheck(f))
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := LoadVerifiedExportBundle(ctx, exportCheck(f)); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
	t.Setenv("TMPDIR", f.Dir)
	if _, err := LoadVerifiedExportBundle(t.Context(), exportCheck(f)); err == nil || !strings.Contains(err.Error(), "external temporary") {
		t.Fatal("accepted temporary writes in run", err)
	}
}
