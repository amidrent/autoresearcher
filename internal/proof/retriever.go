package proof

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"crypto/subtle"
	"errors"
	"fmt"
	"io/fs"
	"net/http"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"time"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

const (
	strategistToken = ".strategist_token"
	midproofLock    = ".midproof.lock"
	traceName       = "citations_trace.json"
)

var (
	ErrStrategist    = errors.New("active Strategist token required")
	ErrPrivateQuery  = errors.New("mid-proof query not authorized for public disclosure")
	ErrMidproofQuota = errors.New("mid-proof query quota exhausted")
	errAdmission     = errors.New("mid-proof lookup requires fresh positive live admission")
)

// StrategistTurn is held by Domain 0 only. A leftover token after a crash is
// not a capability: the kernel releases the controller's exclusive lease.
type StrategistTurn struct {
	stage *PinnedDir
	file  *os.File
}

func BeginStrategistTurn(runRoot string) (*StrategistTurn, error) {
	d, err := openStage(runRoot, false)
	if err != nil {
		return nil, err
	}
	if err := activeStage(d); err != nil {
		d.Close()
		return nil, err
	}
	f, err := lockFile(d, strategistToken, os.O_WRONLY|os.O_CREATE|os.O_EXCL, syscall.LOCK_EX|syscall.LOCK_NB)
	if err != nil {
		d.Close()
		return nil, ErrStrategist
	}
	turn := &StrategistTurn{d, f}
	if _, err = f.WriteString(rand.Text()); err != nil || f.Sync() != nil || d.checkFile(f, strategistToken) != nil {
		turn.Close()
		return nil, ErrStrategist
	}
	return turn, nil
}

// TokenFile is for the trusted host invocation, never a worker mount or IPC field.
func (t *StrategistTurn) TokenFile() string { return filepath.Join(t.stage.path, strategistToken) }

func (t *StrategistTurn) Close() error {
	err := t.stage.checkFile(t.file, strategistToken)
	if err == nil {
		err = t.stage.root.Remove(strategistToken)
	}
	return errors.Join(err, t.file.Close(), t.stage.dir.Sync(), t.stage.Close())
}

func activeStage(d *PinnedDir) error {
	// RunMeta is only published on terminal return. Malformed, partially
	// committed and inaccessible terminal artifacts are not live turns.
	for _, name := range []string{metaName, provenanceName, journalName, "BARRIER_REPORT.md"} {
		if _, err := d.root.Lstat(name); !errors.Is(err, fs.ErrNotExist) {
			return ErrStrategist
		}
	}
	data, err := d.ReadFile(guardName, 1<<20)
	if errors.Is(err, fs.ErrNotExist) {
		return nil
	}
	var guard struct {
		WavesCompleted        int    `json:"waves_completed"`
		ConsecutiveStallWaves int    `json:"consecutive_stall_waves"`
		BestSorryCount        int    `json:"best_sorry_count"`
		Status                string `json:"status,omitzero"`
	}
	if err != nil || novelty.Decode(data, &guard) != nil || guard.Status != "" && guard.Status != "running" {
		return ErrStrategist
	}
	return nil
}

type tokenDigest [sha256.Size]byte

func tokenAt(d *PinnedDir, name string, live bool) (tokenDigest, error) {
	f, err := d.openRegular(name, os.O_RDONLY, 0)
	if err != nil {
		return tokenDigest{}, ErrStrategist
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil || st.Mode() != 0600 {
		return tokenDigest{}, ErrStrategist
	}
	raw, err := d.readOpen(f, name, 512)
	defer clear(raw)
	if err != nil || len(raw) == 0 || live && syscall.Flock(int(f.Fd()), syscall.LOCK_SH|syscall.LOCK_NB) != syscall.EWOULDBLOCK {
		return tokenDigest{}, ErrStrategist
	}
	return sha256.Sum256(raw), nil
}

func presentedToken(name string) (tokenDigest, error) {
	if name == "" || filepath.Clean(name) != name {
		return tokenDigest{}, ErrStrategist
	}
	d, err := PinDir(filepath.Dir(name))
	if err != nil {
		return tokenDigest{}, ErrStrategist
	}
	defer d.Close()
	return tokenAt(d, filepath.Base(name), false)
}

func (token tokenDigest) check(stage *PinnedDir) error {
	active, err := tokenAt(stage, strategistToken, true)
	if err != nil || subtle.ConstantTimeCompare(active[:], token[:]) != 1 {
		return ErrStrategist
	}
	return activeStage(stage)
}

// Retriever is host configuration, never part of a model-supplied query.
// The external policy's parent is the trust root, as for paper-run.
type Retriever struct {
	RunDir, PolicyPath, StrategistTokenFile, CredentialsEnv string
	MaxQueries                                              int
	Transport                                               http.RoundTripper
}

type RetrievedRefs struct {
	QueryID string `json:"query_id"`
	novelty.MidproofPage
}

// Evaluate replays the signed live sweep (including its <24h TTL), challenge,
// falsification and criteria. The scorecard itself has no wall-clock field;
// also bound the age of the signed Stage 3 execution, not the file mtime.
func (r Retriever) admitted(root *PinnedDir) (admission.Problem, error) {
	var receipt admission.Receipt
	before, err := root.ReadFile(admission.ReceiptPath, 4<<20)
	if err != nil || novelty.Decode(before, &receipt) != nil {
		return admission.Problem{}, errAdmission
	}
	card, err := admission.Evaluate(root.path, r.PolicyPath)
	if err != nil || card.HardFail || !card.Admitted() || admission.CheckScorecard(root.path, card) != nil {
		return admission.Problem{}, errAdmission
	}
	after, err := root.ReadFile(admission.ReceiptPath, 4<<20)
	executed, timeErr := time.Parse(time.RFC3339, receipt.ExecutedAt)
	age := time.Since(executed)
	if err != nil || !bytes.Equal(before, after) || timeErr != nil || age < -5*time.Minute || age >= 24*time.Hour {
		return admission.Problem{}, errAdmission
	}
	var p admission.Problem
	data, err := root.ReadFile(admission.ProblemPath, 4<<20)
	if err != nil || novelty.Decode(data, &p) != nil {
		return admission.Problem{}, errAdmission
	}
	canonical, err := novelty.Canonical(p)
	if err != nil || digest(canonical) != card.ProblemSHA256 {
		return admission.Problem{}, errAdmission
	}
	return p, nil
}

func (r Retriever) client(root *PinnedDir) (novelty.MidproofClient, error) {
	policy, err := filepath.Abs(r.PolicyPath)
	if err != nil {
		return novelty.MidproofClient{}, errAdmission
	}
	trust := filepath.Dir(policy)
	for _, file := range []string{trust, r.CredentialsEnv} {
		if file == "" {
			continue
		}
		abs, err := filepath.Abs(file)
		rel, relErr := filepath.Rel(root.path, abs)
		if err != nil || relErr != nil || filepath.IsLocal(rel) {
			return novelty.MidproofClient{}, errors.New("mid-proof trust material must be outside the run")
		}
	}
	creds, err := novelty.LoadRegistryCredentials(r.CredentialsEnv)
	return novelty.MidproofClient{TrustDir: trust, Credentials: creds, Transport: r.Transport}, err
}

var (
	queryChars = regexp.MustCompile(`^[\pL\pM\pN_.' (){},:\[\]→↔∀∃×=+*?≤≥<>≠∧∨¬∈∉⊆∣^/|√-]+$`)
	queryWords = regexp.MustCompile(`[\pL\pM\pN_']+(?:\.[\pL\pM\pN_']+)*`)
	// Never consume the next command as the label of an anonymous section.
	leanDeclName = regexp.MustCompile(`\b(?:section[ \t]+|` +
		`instance\s*\(\s*priority\s*:=[^)]*\)\s*|` +
		`(?:theorem|lemma|def|abbrev|opaque|axiom|constant|instance|inductive|structure|class(?:\s+inductive)?|namespace)\s+)` +
		`([\pL_][\pL\pM\pN_']*(?:\.[\pL_][\pL\pM\pN_']*)*)`)
	quotedName   = regexp.MustCompile(`\.?«[^»\n]*»`)
	leanKeywords = strings.Fields(`
		theorem lemma def abbrev opaque axiom constant instance inductive structure class
		namespace section end open variable universe import private protected public noncomputable
		unsafe partial where nonrec example include omit export setoption mutual deriving
	`)
	// Deliberately small supplement to the signed public search terms and
	// Stage 2 Mathlib vocabulary. Unknown words require a new public intake.
	mathWords = strings.Fields(`
		theorem lemma proof inequality inequalities identity sum product bound bounds norm
		convex convexity optimization robust linear conic duality matrix vector space polynomial
		graph number theory prime numbers cauchy schwarz holder triangle induction arithmetic
		limit convergence continuous derivative integral function set finite natural real group
		ring field math mathlib lean lean4 problem conjecture erdos erdős add_comm add_assoc
		mul_comm mul_assoc nat.add_comm nat.mul_comm real.sqrt_sq finset.sum_le_sum
	`)
)

func compactTerm(s string) string {
	return strings.ToLower(strings.Join(ftsWord.FindAllString(s, -1), ""))
}

// Keep quoted identifiers as single tokens through the static lexer, even
// when adjacent to a keyword (lemma«x») or a qualifier (A.«x»).
func unquoteLeanName(s string) string {
	if strings.HasPrefix(s, ".") {
		return "._" + compactTerm(s)
	}
	return " _" + compactTerm(s)
}

// Check each component and cumulative prefix, including the full name.
// Standard container roots alone are not private identifiers.
func leaksDeclName(name string, namespace bool, matches func(string) bool) bool {
	var prefix strings.Builder
	for name != "" {
		part, rest, more := strings.Cut(name, ".")
		name = rest
		key := compactTerm(part)
		container := prefix.Len() == 0 && (namespace || more) && oneOf(part, "_root_", "Challenge", "Solution")
		prefix.WriteString(key)
		if container || slices.Contains(leanKeywords, key) {
			continue
		}
		if matches(key) || matches(prefix.String()) {
			return true
		}
	}
	return false
}

// Always deny custom names (including unqualified leaves, case changes and
// split snake/camel spellings) on a non-public problem. This is independent
// of the permission to send private statements to an authenticated reviewer.
func leaksPrivateName(p admission.Problem, challenge []byte, query string) bool {
	joined := compactTerm(query)
	words := ftsWord.FindAllString(strings.ToLower(query), -1)
	matches := func(key string) bool {
		return key != "" && (slices.Contains(words, key) || key == joined || len(key) >= 4 && strings.Contains(joined, key))
	}
	for _, private := range []string{p.RunID, p.ProblemID, p.Title, p.Statement} {
		if matches(compactTerm(private)) {
			return true
		}
	}
	if leaksDeclName(p.TargetDecl, false, matches) || leaksDeclName(p.ChallengeDecl, false, matches) {
		return true
	}
	// Lean comments can themselves be the separator between command and name.
	source := quotedName.ReplaceAllStringFunc(string(challenge), unquoteLeanName)
	source = verifier.StripLeanCommentsAndStrings(strings.ReplaceAll(source, "/-", " /-"))
	for _, match := range leanDeclName.FindAllStringSubmatch(source, -1) {
		if leaksDeclName(match[1], strings.HasPrefix(match[0], "namespace"), matches) {
			return true
		}
	}
	return false
}

func publicQuery(p admission.Problem, challenge []byte, query string) bool {
	if !queryChars.MatchString(query) || strings.Contains(query, "--") || strings.Contains(query, "/-") {
		return false
	}
	public := map[string]bool{}
	for _, term := range p.PublicSearchTerms {
		for _, word := range queryWords.FindAllString(term, -1) {
			public[strings.ToLower(word)] = true
		}
	}
	if p.PublicBenchmark {
		for _, word := range queryWords.FindAllString(p.ProblemID, -1) {
			public[strings.ToLower(word)] = true
		}
	} else if leaksPrivateName(p, challenge, query) {
		return false
	}
	// Even on public benchmarks, arbitrary prose, unlisted identifiers and
	// the rest of the private intake never become authorized search terms.
	words := queryWords.FindAllString(query, -1)
	for _, word := range words {
		w := strings.ToLower(word)
		if !public[w] && !slices.Contains(mathWords, w) && !novelty.PublicMathType(word) {
			return false
		}
	}
	return len(words) > 0
}

func (r Retriever) authorize(root *PinnedDir, query string) error {
	p, err := r.admitted(root)
	if err != nil {
		return err
	}
	challenge, err := root.ReadFile(admission.ChallengePath, 32<<20)
	if err != nil || digest(challenge) != p.ChallengeSHA256 {
		return errAdmission
	}
	if !publicQuery(p, challenge, query) {
		return ErrPrivateQuery
	}
	return nil
}

type citationLog struct {
	stage *PinnedDir
	lock  *os.File
	trace CitationsTrace
}

func openCitations(ctx context.Context, stage *PinnedDir, limit int) (*citationLog, error) {
	for {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		lock, err := lockFile(stage, midproofLock, os.O_RDWR|os.O_CREATE, syscall.LOCK_EX|syscall.LOCK_NB)
		if errors.Is(err, syscall.EWOULDBLOCK) {
			select {
			case <-ctx.Done():
				return nil, ctx.Err()
			case <-time.After(10 * time.Millisecond):
				continue
			}
		}
		if err != nil {
			return nil, err
		}
		log := &citationLog{stage: stage, lock: lock}
		if err := log.load(limit); err != nil {
			lock.Close()
			return nil, err
		}
		return log, nil
	}
}

func (l *citationLog) load(limit int) error {
	// A two-byte high-water mark on the permanent inode detects deletion,
	// rollback or quota inflation of the trace between controller processes.
	mark, err := l.stage.readOpen(l.lock, midproofLock, 2)
	if err != nil || len(mark) == 1 {
		return ErrInvalid
	}
	raw, err := l.stage.ReadFile(traceName, 1<<20)
	if errors.Is(err, fs.ErrNotExist) && len(mark) == 0 {
		// Lock creation alone is not a reservation. Only a lookup needs a
		// new trace; finalization (limit == 0) leaves it absent.
		if limit > 0 {
			l.trace = CitationsTrace{SchemaVersion: CitationsTraceSchema, MaxQueries: limit}
		}
		return nil
	}
	if err != nil || Decode(raw, &l.trace) != nil {
		return ErrInvalid
	}
	if len(mark) == 2 && (int(mark[0]) < l.trace.MaxQueries || int(mark[1]) > len(l.trace.Entries)) {
		return ErrInvalid
	}
	return nil
}

func (l *citationLog) save() error {
	if err := l.stage.checkFile(l.lock, midproofLock); err != nil {
		return err
	}
	if err := activeStage(l.stage); err != nil {
		return err
	}
	if err := l.trace.Validate(); err != nil {
		return err
	}
	data, err := novelty.Canonical(l.trace)
	if err != nil {
		return err
	}
	return l.stage.WriteAtomic(traceName, data)
}

func (l *citationLog) charge() error {
	// The trace is durable first. A crash between writes can only leave the
	// trace stricter than the mark; neither failed nor torn calls get a retry.
	if err := l.save(); err != nil {
		return err
	}
	mark := []byte{byte(l.trace.MaxQueries), byte(len(l.trace.Entries))}
	if _, err := l.lock.WriteAt(mark, 0); err != nil {
		return err
	}
	return l.lock.Sync()
}

func (l *citationLog) reserve(q MidproofQuery, limit int) (*CitationEntry, error) {
	spent := len(l.trace.Entries)
	// Never erase already-spent slots when a caller tightens the cap.
	if limit < l.trace.MaxQueries {
		l.trace.MaxQueries = max(spent, limit)
		if spent >= limit {
			return nil, errors.Join(ErrMidproofQuota, l.charge())
		}
	}
	if spent >= l.trace.MaxQueries {
		return nil, ErrMidproofQuota
	}
	l.trace.Entries = append(l.trace.Entries, CitationEntry{
		QueryID: fmt.Sprintf("q-%03d", spent+1), BranchID: q.BranchID, Source: q.Source,
		QuerySHA256: digest([]byte(q.Query)), Status: "reserved", Disposition: "consulted",
		TimestampUTC: time.Now().UTC().Format(time.RFC3339Nano),
	})
	return &l.trace.Entries[spent], l.charge()
}

func refsPath(id string) string { return "retrieved_refs/" + id + ".json" }

// Lookup holds the run-local quota lock through delivery. The host-wide
// provider lock is independent; controller-owned .run_mutation.lock is never
// reacquired inside the Strategist turn.
func (r Retriever) Lookup(ctx context.Context, q MidproofQuery) (RetrievedRefs, error) {
	if r.MaxQueries < 1 || r.MaxQueries > 12 || !branchPattern.MatchString(q.BranchID) || q.BranchID == "fast_pass" {
		return RetrievedRefs{}, ErrInvalid
	}
	if err := ctx.Err(); err != nil {
		return RetrievedRefs{}, err
	}
	root, err := PinDir(r.RunDir)
	if err != nil {
		return RetrievedRefs{}, err
	}
	defer root.Close()
	stage, err := root.subdir(proofDir, false)
	if err != nil {
		return RetrievedRefs{}, ErrStrategist
	}
	defer stage.Close()
	token, err := presentedToken(r.StrategistTokenFile)
	if err != nil || token.check(stage) != nil {
		return RetrievedRefs{}, ErrStrategist
	}
	client, err := r.client(root)
	if err != nil {
		return RetrievedRefs{}, err
	}
	if err := client.Validate(q.Source, q.Query, q.TopK); err != nil {
		return RetrievedRefs{}, err
	}
	if err := r.authorize(root, q.Query); err != nil {
		return RetrievedRefs{}, err
	}
	if err := token.check(stage); err != nil {
		return RetrievedRefs{}, err
	}
	if err := ctx.Err(); err != nil {
		return RetrievedRefs{}, err
	}
	log, err := openCitations(ctx, stage, r.MaxQueries)
	if err != nil {
		return RetrievedRefs{}, err
	}
	defer log.lock.Close()
	if err := token.check(stage); err != nil {
		return RetrievedRefs{}, err
	}
	if err := ctx.Err(); err != nil {
		return RetrievedRefs{}, err
	}
	entry, err := log.reserve(q, r.MaxQueries)
	if err != nil {
		return RetrievedRefs{}, err
	}
	client.BeforeDispatch = func() error {
		if err := r.authorize(root, q.Query); err != nil {
			return err
		}
		if err := stage.checkFile(log.lock, midproofLock); err != nil {
			return err
		}
		return token.check(stage)
	}
	page, err := client.Lookup(ctx, q.Source, q.Query, q.TopK)
	if err != nil {
		entry.Status, entry.Disposition = "failed", "abandoned"
		return RetrievedRefs{}, errors.Join(err, log.save())
	}
	if err := token.check(stage); err != nil {
		return RetrievedRefs{}, err
	}
	refs := RetrievedRefs{QueryID: entry.QueryID, MidproofPage: page}
	return log.deliver(entry, refs, client.Credentials)
}

func (l *citationLog) deliver(e *CitationEntry, refs RetrievedRefs, creds novelty.RegistryCredentials) (RetrievedRefs, error) {
	data, err := novelty.Canonical(refs)
	if err != nil || !refs.SecretRedactionChecked || creds.ContainsSecret(string(data)) {
		return RetrievedRefs{}, ErrInvalid
	}
	if err := l.stage.publish(refsPath(e.QueryID), data, 0600, true); err != nil {
		return RetrievedRefs{}, err
	}
	e.ResultSHA256, e.Status, e.SecretRedactionChecked = digest(data), "delivered", true
	if err := l.save(); err != nil {
		return RetrievedRefs{}, err
	}
	return refs, nil
}

// ValidateQueryDispositions requires a bijection with the IDs delivered to
// this turn, not just individual well-formed disposition objects.
func ValidateQueryDispositions(deliveredIDs []string, dispositions []QueryDisposition) error {
	if dispositions == nil || len(deliveredIDs) != len(dispositions) || !unique(deliveredIDs) {
		return ErrInvalid
	}
	pending := make(map[string]bool, len(deliveredIDs))
	for _, id := range deliveredIDs {
		pending[id] = true
	}
	for _, q := range dispositions {
		if !pending[q.QueryID] || q.Validate() != nil {
			return ErrInvalid
		}
		delete(pending, q.QueryID)
	}
	return nil
}

func (l *citationLog) attribute(e *CitationEntry, q QueryDisposition, contributing bool) error {
	data, err := l.stage.ReadFile(refsPath(e.QueryID), 1<<20)
	var refs RetrievedRefs
	if err != nil || digest(data) != e.ResultSHA256 || novelty.Decode(data, &refs) != nil || refs.QueryID != e.QueryID ||
		refs.Source != e.Source || !refs.SecretRedactionChecked || len(refs.Hits) > 15 {
		return ErrInvalid
	}
	if q.Disposition == "discarded" {
		e.Disposition = "consulted"
		return nil
	}
	// Do not let the model substitute a different work, or a made-up key,
	// for a delivered result. Resolve even a key-only answer to its real ID.
	for _, hit := range refs.Hits {
		if q.CitationKey != "" && q.CitationKey != hit.CitationKey || q.CanonicalID != "" && q.CanonicalID != hit.CanonicalID {
			continue
		}
		e.CitationKey, e.CanonicalID = hit.CitationKey, hit.CanonicalID
		e.Disposition, e.UsedInWinningProof = "abandoned", contributing
		if contributing {
			e.Disposition = "used_in_winning_proof"
		}
		return nil
	}
	return ErrInvalid
}

// FinalizeWinningCitations runs once before generation sealing. The controller
// passes the validated dispositions from all turns and only branches whose
// verified Vault lemmas contributed to this winner.
func FinalizeWinningCitations(runRoot, winner string, vaultBranches []string, dispositions []QueryDisposition) error {
	if !branchPattern.MatchString(winner) || !unique(vaultBranches) {
		return ErrInvalid
	}
	for _, id := range vaultBranches {
		if !branchPattern.MatchString(id) {
			return ErrInvalid
		}
	}
	stage, err := openStage(runRoot, false)
	if err != nil {
		return err
	}
	defer stage.Close()
	if err := activeStage(stage); err != nil {
		return err
	}
	log, err := openCitations(context.Background(), stage, 0)
	if err != nil {
		return err
	}
	defer log.lock.Close()
	var delivered []string
	for _, e := range log.trace.Entries {
		if e.Status == "delivered" {
			delivered = append(delivered, e.QueryID)
		}
	}
	// Appending empty per-turn arrays to a nil aggregate leaves it nil.
	if len(delivered) == 0 && dispositions == nil {
		dispositions = []QueryDisposition{}
	}
	if err := ValidateQueryDispositions(delivered, dispositions); err != nil {
		return err
	}
	if len(log.trace.Entries) == 0 {
		return nil // no reservations, no trace to seal
	}
	byID := map[string]QueryDisposition{}
	for _, q := range dispositions {
		byID[q.QueryID] = q
	}
	for i := range log.trace.Entries {
		e := &log.trace.Entries[i]
		if e.Status != "delivered" {
			e.Disposition = "abandoned"
			continue
		}
		if e.UsedInWinningProof || e.CitationKey != "" || e.CanonicalID != "" || !branchPattern.MatchString(e.BranchID) {
			return ErrInvalid
		}
		if err := log.attribute(e, byID[e.QueryID], e.BranchID == winner || slices.Contains(vaultBranches, e.BranchID)); err != nil {
			return err
		}
	}
	return log.save()
}
