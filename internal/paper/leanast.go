package paper

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"path"
	"regexp"
	"slices"
	"strings"
	"syscall"
	"unicode/utf8"

	"autoresearcher/internal/novelty"
	"autoresearcher/internal/v6/verifier"
)

const (
	challengeFile = "01_intake/Challenge.lean"
	auditFile     = "05_verify/audit-receipt.json"
	// The challenge and all Solution modules share these limits.
	maxProofFiles  = 256
	maxProofBytes  = 64 << 20
	maxModuleBytes = 32 << 20
)

// SolutionMetrics is a source measurement, never evidence of elaboration.
// LOC uses the same physical-line convention as the v6 verifier inventory.
type SolutionMetrics struct {
	SolutionLOC          int `json:"solution_loc"`
	SolutionDeclCount    int `json:"solution_decl_count"`
	CaseSplitCount       int `json:"case_split_count"`
	RepetitionGroupCount int `json:"repetition_group_count"`
}

var (
	fallbackDecl  = regexp.MustCompile(`^(?:@\[.*?\]\s*)?(?:(?:public|private|protected|noncomputable|local|scoped)\s+)*(theorem|lemma|def|abbrev|opaque|instance|structure|class|inductive)\b`)
	fallbackSplit = regexp.MustCompile(`\b(?:cases|rcases|by_cases|induction|split|split_ifs|casesm)\b`)
	shapeToken    = regexp.MustCompile(`[\pL\pM\pN_'!?′.]+|:=|=>|<;>|[^\s]`)
)

// AnalyzeSolutionBytes deliberately does not parse or count the challenge.
// An unsupported command in one module must not erase metrics for its siblings.
func AnalyzeSolutionBytes(challengeBytes []byte, solutionFiles map[string][]byte) SolutionMetrics {
	var result SolutionMetrics
	groups := map[string]int{}
	for file, raw := range solutionFiles {
		if !fs.ValidPath(file) || !strings.HasSuffix(file, ".lean") || path.Base(file) == "Challenge.lean" || len(raw) == 0 {
			continue
		}
		src := string(raw)
		result.SolutionLOC += 1 + strings.Count(strings.TrimRight(src, "\n"), "\n")
		lines := strings.Split(verifier.StripLeanCommentsAndStrings(src), "\n")
		mod, err := parseLean(file, src)
		if err != nil || len(lines) != strings.Count(src, "\n")+1 {
			result.fallback(lines, groups)
			continue
		}
		var tactics TacticMetrics
		result.SolutionDeclCount += len(mod.decls)
		for _, d := range mod.decls {
			d.tactics(&tactics)
			addShape(groups, d.Kind, lines[d.LineStart-1:d.LineEnd])
		}
		result.CaseSplitCount += tactics.CaseSplitCount
	}
	for _, n := range groups {
		if n >= 3 {
			result.RepetitionGroupCount++
		}
	}
	return result
}

func (m *SolutionMetrics) fallback(lines []string, groups map[string]int) {
	start, kind := 0, ""
	for i, line := range lines {
		text := strings.TrimSpace(line)
		if decl := fallbackDecl.FindStringSubmatch(text); decl != nil {
			addShape(groups, kind, lines[start:i])
			start, kind = i, decl[1]
			m.SolutionDeclCount++
		} else if text == "end" || strings.HasPrefix(text, "end ") {
			addShape(groups, kind, lines[start:i])
			kind = ""
		}
		m.CaseSplitCount += len(fallbackSplit.FindAllStringIndex(text, -1))
	}
	addShape(groups, kind, lines[start:])
}

// Keep tactic heads, proof structure and operators; abstract identifiers and
// numerals so renaming binders or changing constants does not split a group.
// Comments and blank lines cannot pad a small lemma to the eight-line floor.
func addShape(groups map[string]int, kind string, lines []string) {
	if len(lines) < 8 || kind != "theorem" && kind != "lemma" {
		return
	}
	var shape strings.Builder
	loc := 0
	for _, line := range lines {
		tokens := shapeToken.FindAllString(line, -1)
		if len(tokens) == 0 {
			continue
		}
		loc++
		for _, token := range tokens {
			switch token {
			case "by", "have", "let", "calc", "fun", "match", "with", "if", "then", "else", "show", "rw", "simp", "simpa", "exact", "apply", "refine", "intro", "constructor", "rfl", "cases", "rcases", "by_cases", "induction", "ring", "linarith", "omega":
				shape.WriteString(token)
			default:
				first, _ := utf8.DecodeRuneInString(token)
				if identStart(first) || first >= '0' && first <= '9' {
					token = "_"
				}
				shape.WriteString(token)
			}
		}
	}
	if loc >= 8 {
		groups[shape.String()]++
	}
}

// SolutionKey is the identity used in SolutionDeclarations dependency edges.
// Keep the source name for display; only private names need a module scope.
func (d LeanDecl) SolutionKey() string {
	if d.Visibility == "private" {
		return fmt.Sprintf("private:%q:%s", d.File, d.Name)
	}
	return d.Name
}

// SolutionDeclarations links only Solution modules. Unlike the routing
// metrics, public-name protection and graph publication must fail closed if
// a source span or a reference cannot be established by the parser.
func SolutionDeclarations(files map[string][]byte) ([]LeanDecl, error) {
	modules := make(map[string]*leanModule, len(files))
	for file, src := range files {
		name := strings.ReplaceAll(strings.TrimSuffix(file, ".lean"), "/", ".")
		if !fs.ValidPath(file) || !strings.HasPrefix(file, "Solution/") || !strings.HasSuffix(file, ".lean") || strings.ContainsAny(file, "\\%\x00") || modules[name] != nil {
			return nil, errors.New("invalid or duplicate solution module")
		}
		m, err := parseLean(file, string(src))
		if err != nil {
			return nil, err
		}
		modules[name] = m
	}
	idx, err := indexModules(modules, LeanDecl.SolutionKey)
	if err != nil {
		return nil, err
	}
	for _, m := range modules {
		if err := idx.linkSolutionModule(m); err != nil {
			return nil, err
		}
	}
	idx.separateRecursion()
	decls := make([]LeanDecl, 0, len(idx.decls))
	for _, name := range slices.Sorted(maps.Keys(idx.decls)) {
		decls = append(decls, idx.decls[name].LeanDecl)
	}
	return decls, nil
}

// Resolve source spellings with this module's private names in scope, then
// store stable keys before computing recursive edges across the whole index.
func (idx leanIndex) linkSolutionModule(m *leanModule) error {
	local := idx
	if slices.ContainsFunc(m.decls, func(d *leanSyntax) bool { return d.Visibility == "private" }) {
		local.decls = maps.Clone(idx.decls)
		for _, d := range m.decls {
			if d.Visibility != "private" {
				continue
			}
			if other := idx.decls[d.Name]; other != nil && other.module == m {
				return fmt.Errorf("duplicate Lean declaration %s", d.Name)
			}
			local.decls[d.Name] = d
		}
	}
	for _, d := range m.decls {
		if err := local.link(d, &TacticMetrics{}); err != nil {
			return err
		}
		for i, name := range d.Dependencies {
			d.Dependencies[i] = local.decls[name].SolutionKey()
		}
		slices.Sort(d.Dependencies)
	}
	return nil
}

func verifiedInventory(r verifier.Receipt) bool {
	return r.SchemaVersion == "ar-v6.audit.v1" && r.Status == "verified" && r.ComparatorPass && r.LeancheckerPass && r.SorryCount == 0 &&
		r.TargetDecl != "" && len(r.SolutionFiles) > 0 && len(r.SolutionFiles) <= maxProofFiles-1 &&
		fs.ValidPath(r.ChallengePath) && !strings.ContainsAny(r.ChallengePath, "\\%\x00") && path.Base(r.ChallengePath) == "Challenge.lean"
}

// AnalyzeProof inventories source references, not elaborated kernel terms. It
// consumes a Stage 5 receipt; proof admission and verification stay in Stage 5.
// Hash the original receipt bytes (including indentation and trailing newline),
// never the canonical re-encoding used for the semantic comparison.
func AnalyzeProof(runRoot *os.Root, receipt verifier.Receipt) (ProofProfile, error) {
	var zero ProofProfile
	if runRoot == nil || !verifiedInventory(receipt) {
		return zero, errors.New("missing verified proof inventory")
	}
	raw, err := readProofFile(runRoot, auditFile, 4<<20)
	if err != nil {
		return zero, err
	}
	var disk verifier.Receipt
	if err := novelty.Decode(raw, &disk); err != nil {
		return zero, fmt.Errorf("%s: %w", auditFile, err)
	}
	got, err := novelty.Canonical(disk)
	if err != nil {
		return zero, err
	}
	want, err := novelty.Canonical(receipt)
	if err != nil || !bytes.Equal(got, want) {
		return zero, errors.New("audit receipt differs from supplied inventory")
	}
	sources := proofSources{root: runRoot, modules: map[string]*leanModule{}, remaining: maxProofBytes}
	if err := sources.addModule(challengeFile, "Challenge", receipt.ChallengeSHA256); err != nil {
		return zero, err
	}
	for _, file := range receipt.SolutionFiles {
		if !fs.ValidPath(file.Path) || !strings.HasPrefix(file.Path, "Solution/") || !strings.HasSuffix(file.Path, ".lean") || strings.ContainsAny(file.Path, "\\%\x00") {
			return zero, fmt.Errorf("unsafe Lean solution path %q", file.Path)
		}
		module := strings.ReplaceAll(strings.TrimSuffix(file.Path, ".lean"), "/", ".")
		if err := sources.addModule("04_proof/"+file.Path, module, file.SHA256); err != nil {
			return zero, err
		}
	}
	p := ProofProfile{SchemaVersion: ProofProfileSchema, AuditReceiptSHA256: fmt.Sprintf("%x", sha256.Sum256(raw)), ChallengeSHA256: receipt.ChallengeSHA256,
		TargetDecl: receipt.TargetDecl, ResolvedProofDecl: receipt.ResolvedProofDecl, ModuleCount: len(sources.modules)}
	if err := p.analyze(sources.modules); err != nil {
		return zero, err
	}
	return p, nil
}

func readProofFile(root *os.Root, name string, limit int64) ([]byte, error) {
	if !fs.ValidPath(name) {
		return nil, fmt.Errorf("invalid proof artifact path %q", name)
	}
	for dir := path.Dir(name); dir != "." && dir != "/"; dir = path.Dir(dir) {
		st, err := root.Lstat(dir)
		if err != nil || !st.IsDir() {
			return nil, fmt.Errorf("unsafe or missing directory %s", dir)
		}
	}
	before, err := root.Lstat(name)
	if err != nil || !before.Mode().IsRegular() {
		return nil, fmt.Errorf("missing or unsafe proof artifact %s", name)
	}
	f, err := root.OpenFile(name, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	st, err := f.Stat()
	if err != nil || !os.SameFile(before, st) || !st.Mode().IsRegular() || st.Size() > limit || st.Sys().(*syscall.Stat_t).Nlink != 1 {
		return nil, fmt.Errorf("unsafe proof artifact %s", name)
	}
	b, err := io.ReadAll(io.LimitReader(f, limit+1))
	if err != nil || int64(len(b)) > limit || len(bytes.TrimSpace(b)) == 0 {
		return nil, fmt.Errorf("unreadable, empty or oversized %s", name)
	}
	return b, nil
}

type proofSources struct {
	root      *os.Root
	modules   map[string]*leanModule
	remaining int64
}

func (s *proofSources) addModule(file, name, hash string) error {
	if s.modules[name] != nil {
		return fmt.Errorf("duplicate Lean module %s", name)
	}
	raw, err := readProofFile(s.root, file, min(maxModuleBytes, s.remaining))
	if err != nil {
		return err
	}
	if fmt.Sprintf("%x", sha256.Sum256(raw)) != hash {
		return fmt.Errorf("%s: SHA-256 mismatch", file)
	}
	m, err := parseLean(file, string(raw))
	if err != nil {
		return fmt.Errorf("%s: %w", file, err)
	}
	s.remaining -= int64(len(raw))
	s.modules[name] = m
	return nil
}

func indexModules(modules map[string]*leanModule, key func(LeanDecl) string) (leanIndex, error) {
	idx := leanIndex{decls: map[string]*leanSyntax{}, imports: map[*leanModule]map[*leanModule]bool{}}
	for _, name := range slices.Sorted(maps.Keys(modules)) {
		m := modules[name]
		for _, d := range m.decls {
			id := key(d.LeanDecl)
			if idx.decls[id] != nil {
				return idx, fmt.Errorf("duplicate Lean declaration %s", d.Name)
			}
			idx.decls[id] = d
		}
		visible := map[*leanModule]bool{}
		pending := slices.Clone(m.imports)
		for len(pending) > 0 {
			x := modules[pending[0]]
			pending = pending[1:]
			if x == m {
				return idx, fmt.Errorf("cyclic module import at %s", name)
			}
			if x != nil && !visible[x] {
				visible[x] = true
				pending = append(pending, x.imports...)
			}
		}
		idx.imports[m] = visible
	}
	return idx, nil
}

func matchesTarget(name, target string) bool {
	return name == target || strings.HasSuffix(name, "."+target)
}

func (p *ProofProfile) analyze(modules map[string]*leanModule) error {
	idx, err := indexModules(modules, func(d LeanDecl) string { return d.Name })
	if err != nil {
		return err
	}
	names := slices.Sorted(maps.Keys(idx.decls))
	if p.ResolvedProofDecl == "" {
		for _, name := range names {
			if idx.decls[name].File != challengeFile && matchesTarget(name, p.TargetDecl) {
				if p.ResolvedProofDecl != "" {
					return fmt.Errorf("ambiguous proof target %s", p.TargetDecl)
				}
				p.ResolvedProofDecl = name
			}
		}
	}
	target := idx.decls[p.ResolvedProofDecl]
	if target == nil || target.File == challengeFile || !matchesTarget(target.Name, p.TargetDecl) {
		return fmt.Errorf("unresolved proof target %s", p.TargetDecl)
	}
	for _, name := range names {
		if err := idx.link(idx.decls[name], &p.TacticMetrics); err != nil {
			return err
		}
	}
	p.TacticMetrics.ratios()
	idx.separateRecursion()
	done := map[string]bool{}
	for _, name := range names {
		d := idx.decls[name]
		if err := idx.depth(d, done); err != nil {
			return err
		}
		p.Declarations = append(p.Declarations, d.LeanDecl)
		p.DeclarationCounts.add(d)
		p.DAGMetrics.add(d)
	}
	p.DAGMetrics.TargetFanIn = len(target.Dependencies)
	p.DAGMetrics.AvgBranchingFactor = float64(p.DAGMetrics.EdgeCount) / float64(p.DAGMetrics.NodeCount)
	return nil
}

// A mutual block may have forward references that are not recursive. Keep
// those edges. Only intra-cycle references are recorded outside the DAG; the
// result therefore does not depend on DFS order or receipt file ordering.
func (idx leanIndex) separateRecursion() {
	for _, d := range idx.decls {
		d.RecursiveDependencies = []string{}
		if d.scope.mutual == 0 {
			continue
		}
		for _, name := range d.Dependencies {
			if idx.reaches(idx.decls[name], d, map[string]bool{}) {
				d.RecursiveDependencies = append(d.RecursiveDependencies, name)
			}
		}
	}
	for _, d := range idx.decls {
		if len(d.RecursiveDependencies) > 0 {
			d.Dependencies = slices.DeleteFunc(d.Dependencies, func(name string) bool { return slices.Contains(d.RecursiveDependencies, name) })
		}
	}
}

func (idx leanIndex) reaches(from, target *leanSyntax, seen map[string]bool) bool {
	if from == target {
		return true
	}
	if from.module != target.module || from.scope.mutual != target.scope.mutual || seen[from.Name] {
		return false
	}
	seen[from.Name] = true
	for _, name := range from.Dependencies {
		if idx.reaches(idx.decls[name], target, seen) {
			return true
		}
	}
	return false
}

func (idx leanIndex) depth(d *leanSyntax, done map[string]bool) error {
	if complete, visited := done[d.Name]; visited {
		if !complete {
			return fmt.Errorf("cyclic dependency at %s", d.Name)
		}
		return nil
	}
	done[d.Name] = false
	for _, name := range d.Dependencies {
		child := idx.decls[name]
		if err := idx.depth(child, done); err != nil {
			return err
		}
		d.DepDepth = max(d.DepDepth, 1+child.DepDepth)
	}
	done[d.Name] = true
	return nil
}

// Depth counts edges (a leaf has depth zero). Branching is averaged over all
// nodes, including leaves; the target's fan-in counts direct prerequisites.
func (m *DAGMetrics) add(d *leanSyntax) {
	m.NodeCount++
	m.EdgeCount += len(d.Dependencies)
	m.MaxDepDepth = max(m.MaxDepDepth, d.DepDepth)
	m.MaxBranchingFactor = max(m.MaxBranchingFactor, len(d.Dependencies))
	if (d.Kind == "theorem" || d.Kind == "lemma") && len(d.Dependencies) == 0 {
		m.LeafLemmaCount++
	}
}

func (c *DeclarationCounts) add(d *leanSyntax) {
	c.Total++
	switch d.Kind {
	case "theorem":
		c.Theorems++
	case "lemma":
		c.Lemmas++
	case "def", "opaque":
		c.Definitions++
	case "abbrev":
		c.Abbrevs++
	case "structure", "class":
		c.Structures++
	case "inductive":
		c.Inductives++
	case "instance":
		c.Instances++
	}
	switch d.Visibility {
	case "private":
		c.Private++
	case "protected":
		c.Protected++
	}
}
