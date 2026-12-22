package intake

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/proof"
)

// ResearchOptions selects the problem-driven path. The original --topic
// scaffolder remains separate: it may never overwrite an initialized intake.
type ResearchOptions struct {
	Options
	ProblemPath, LocalDir, ClearancePath, FixturesDir string
	Live                                              bool
}

type ResearchReport struct {
	Manifest         evidence.Manifest
	FailedRegistries []string
	FailedPDFs       int
}

type research struct {
	opts        ResearchOptions
	report      ResearchReport
	pin         *proof.PinnedDir
	creds       novelty.RegistryCredentials
	problem     []byte
	tokens      []string
	scrubber    *localPathScrubber
	sources     []rankedSource
	ids, hashes map[string]bool
}

func (o *ResearchOptions) locate() error {
	if o.ProblemPath != "" {
		path, err := filepath.Abs(o.ProblemPath)
		if err != nil {
			return inputErrorf("invalid --problem")
		}
		if o.RunDir == "" {
			o.RunDir = filepath.Dir(filepath.Dir(path))
		}
		want, err := filepath.Abs(filepath.Join(o.RunDir, admission.ProblemPath))
		if err != nil || path != want {
			return inputErrorf("--problem must name the run's %s", admission.ProblemPath)
		}
	}
	if o.RunDir == "" || o.Topic != "" || len(o.Queries) != 0 || o.WriteStarter {
		return inputErrorf("supply --run-dir or --problem without draft flags")
	}
	if o.Live && (o.OfflineLocalOnly || o.FixturesDir != "") || !o.Live && o.CredentialsEnv != "" {
		return inputErrorf("--live conflicts with offline replay and is required for credentials")
	}
	if !o.Live && o.FixturesDir == "" && o.LocalDir == "" && len(o.LocalPDFs) == 0 {
		return inputErrorf("supply --local-pdfs, --local-pdf or --fixtures-dir, or opt in with --live")
	}
	if o.MaxPDFs < 1 || o.MaxPDFs > MaxPDFsLimit {
		return inputErrorf("--max-pdfs out of range")
	}
	return nil
}

func folderPDFs(path string) ([]string, error) {
	dir, err := proof.PinDir(filepath.Clean(path))
	if err != nil {
		return nil, inputErrorf("unsafe --local-pdfs directory")
	}
	defer dir.Close()
	fd, err := dir.BindFile()
	if err != nil {
		return nil, inputErrorf("cannot open --local-pdfs")
	}
	defer fd.Close()
	names, err := fd.Readdirnames(4097)
	if err != nil && !errors.Is(err, io.EOF) || len(names) > 4096 {
		return nil, inputErrorf("unreadable or oversized --local-pdfs directory")
	}
	var paths []string
	for _, name := range names {
		if strings.EqualFold(filepath.Ext(name), ".pdf") {
			paths = append(paths, filepath.Join(path, name))
		}
	}
	if len(paths) == 0 {
		return nil, inputErrorf("no PDFs in --local-pdfs")
	}
	slices.Sort(paths)
	return paths, nil
}

func (r *research) configure(p admission.Problem) error {
	o := &r.opts
	if o.LocalDir != "" {
		paths, err := folderPDFs(o.LocalDir)
		if err != nil {
			return err
		}
		o.LocalPDFs = append(slices.Clone(o.LocalPDFs), paths...)
	}
	o.Topic, o.Queries = p.Title, p.PublicSearchTerms
	if p.PublicBenchmark && len(o.Queries) == 0 {
		o.Queries = []string{p.ProblemID}
	}
	o.OfflineLocalOnly = !o.Live && o.FixturesDir == ""
	// Scan up to the input ceiling but rank down to the requested output count.
	check := o.Options
	check.MaxPDFs = MaxPDFsLimit
	if err := check.Validate(); err != nil {
		return err
	}
	if o.CredentialsEnv != "" {
		if err := r.credentials(); err != nil {
			return err
		}
	}
	terms := append([]string{p.Title, p.Statement, p.ProblemID}, o.Queries...)
	hits, err := CheckDND(o.RepoRoot, p.Title, terms)
	if err != nil {
		return err
	}
	if len(hits) != 0 {
		return ErrDNDBlocked
	}
	r.tokens = QueryTokens(terms)
	r.report.Manifest.PrivateSourcesUsed = p.IsPrivateSource() || o.Private || len(o.LocalPDFs) != 0
	r.scrubber = newLocalPathScrubber(o.LocalPDFs)
	return nil
}

func (r *research) credentials() error {
	path, err := filepath.Abs(r.opts.CredentialsEnv)
	run, runErr := filepath.Abs(r.opts.RunDir)
	rel, relErr := filepath.Rel(run, path)
	if err != nil || runErr != nil || relErr != nil || filepath.IsLocal(rel) {
		return inputErrorf("--credentials-env must be external to the run")
	}
	r.creds, err = novelty.LoadRegistryCredentials(path)
	if err != nil || r.creds.ContainsSecret(string(r.problem)) || slices.ContainsFunc(r.opts.Queries, r.creds.ContainsSecret) ||
		slices.ContainsFunc(r.opts.LocalIDs, r.creds.ContainsSecret) {
		return inputErrorf("invalid registry credentials or disclosure")
	}
	return nil
}

func (r *research) clearance() ([]byte, error) {
	if r.opts.ClearancePath == "" {
		raw, err := r.pin.ReadFile(admission.ClearancePath, 32<<20)
		if errors.Is(err, fs.ErrNotExist) {
			return nil, nil
		}
		return raw, err
	}
	path := filepath.Clean(r.opts.ClearancePath)
	dir, err := proof.PinDir(filepath.Dir(path))
	if err != nil {
		return nil, err
	}
	defer dir.Close()
	return dir.ReadFile(filepath.Base(path), 32<<20)
}

func (r *research) inputs() ([]Candidate, error) {
	raw, err := r.pin.ReadFile(admission.ProblemPath, 4<<20)
	var p admission.Problem
	if err != nil || novelty.Decode(raw, &p) != nil || p.Validate() != nil {
		return nil, inputErrorf("invalid %s", admission.ProblemPath)
	}
	r.problem = raw
	r.report.Manifest = evidence.Manifest{SchemaVersion: evidence.Schema, Policy: evidence.Policy, ProblemSHA256: sha256Hex(raw)}
	if err := r.configure(p); err != nil {
		return nil, err
	}
	seed, err := r.clearance()
	if err != nil {
		return nil, inputErrorf("unsafe or missing novelty clearance")
	}
	if seed == nil {
		return nil, nil
	}
	r.report.Manifest.ClearanceSHA256 = sha256Hex(seed)
	m, err := p.ToCandidateManifest()
	if err != nil {
		return nil, err
	}
	return clearanceHints(seed, m)
}

func (r *research) local(ctx context.Context, hints []Candidate) error {
	for i, name := range r.opts.LocalPDFs {
		if err := ctx.Err(); err != nil {
			return err
		}
		path := filepath.Clean(name)
		dir, err := proof.PinDir(filepath.Dir(path))
		if err != nil {
			return inputErrorf("unsafe local PDF directory #%d", i+1)
		}
		raw, err := dir.ReadFile(filepath.Base(path), MaxLocalPDFBytes)
		dir.Close()
		if err != nil || !bytes.HasPrefix(raw, []byte("%PDF-")) {
			return inputErrorf("unsafe or invalid local PDF #%d", i+1)
		}
		c := Candidate{Registry: SourceKindLocalPDF}
		if len(r.opts.LocalIDs) != 0 {
			c.SourceID, c.HasPublicCanonicalID = strings.ToLower(r.opts.LocalIDs[i]), true
		}
		if err := r.collect(ctx, c, raw, sha256Hex(raw)); err != nil {
			return fmt.Errorf("local PDF #%d: %w", i+1, err)
		}
	}
	r.enrichLocal(hints)
	return nil
}

func (r *research) remote(ctx context.Context, hints []Candidate) error {
	if r.opts.FixturesDir != "" {
		pin, err := proof.PinDir(filepath.Clean(r.opts.FixturesDir))
		if err != nil {
			return inputErrorf("unsafe --fixtures-dir")
		}
		defer pin.Close()
		r.opts.Transport = fixtureTransport{pin}
	}
	ctx, cancel := context.WithTimeout(ctx, 2*time.Minute)
	defer cancel()
	registry := r.discover(ctx, r.opts.Queries)
	r.enrichLocal(registry)
	hits := r.rankRemote(registry, hints)
	attempted := map[string]bool{}
	for _, c := range hits {
		if err := ctx.Err(); err != nil {
			return err
		}
		if len(attempted) >= min(2*r.opts.MaxPDFs, MaxPDFsLimit) || len(r.sources) >= r.opts.MaxPDFs {
			break
		}
		if attempted[c.PDFURL] || c.HasPublicCanonicalID && r.ids[c.SourceID] {
			continue
		}
		attempted[c.PDFURL] = true
		raw, hash, err := DownloadRemotePDF(ctx, r.opts.Transport, c.PDFURL, r.creds)
		if err != nil || r.collect(ctx, c, raw, hash) != nil {
			r.report.FailedPDFs++
		}
	}
	return ctx.Err()
}

// Research enriches an existing problem, never creates drafts and never grants
// admission. Only --live enables network access; fixture replay cannot fall back.
func Research(ctx context.Context, opts ResearchOptions) (ResearchReport, error) {
	if err := ctx.Err(); err != nil {
		return ResearchReport{}, err
	}
	if err := opts.locate(); err != nil {
		return ResearchReport{}, err
	}
	opts.RunDir = filepath.Clean(opts.RunDir)
	pin, err := proof.PinDir(opts.RunDir)
	if err != nil {
		return ResearchReport{}, inputErrorf("missing or unsafe run directory")
	}
	defer pin.Close()
	r := &research{opts: opts, pin: pin, ids: map[string]bool{}, hashes: map[string]bool{}}
	if err := r.mutable(); err != nil {
		return r.report, err
	}
	hints, err := r.inputs()
	if err != nil {
		return r.report, err
	}
	if err := r.local(ctx, hints); err != nil {
		return r.report, err
	}
	if !r.opts.OfflineLocalOnly {
		if err := r.remote(ctx, hints); err != nil {
			return r.report, err
		}
	}
	if err := ctx.Err(); err != nil {
		return r.report, err
	}
	if len(r.sources) == 0 {
		return r.report, ErrNoSources
	}
	r.report.Manifest.Sources = selectSources(r.sources, opts.MaxPDFs)
	err = r.publish()
	return r.report, err
}
