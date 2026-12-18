package proof

import (
	"bytes"
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"unicode/utf8"
)

func solutionFile(file string) bool {
	return local(file) && strings.HasPrefix(file, "Solution/") && strings.HasSuffix(file, ".lean") && !strings.Contains(file, "/.")
}

func (n ProofNode) validSource(phase string) bool {
	if n.File == "" {
		return !oneOf(n.Status, "verified", "proved") && n.LiveSourcePath == "" && n.SourceSHA256 == "" && n.Start == 0 && n.End == 0
	}
	if !solutionFile(n.File) || !local(n.LiveSourcePath) || !hashes(n.SourceSHA256) || n.Start < 1 || n.End < n.Start {
		return false
	}
	if phase == "verified" {
		return n.LiveSourcePath == "04_proof/"+n.File
	}
	if strings.HasPrefix(n.File, "Solution/Vault/") && n.LiveSourcePath == "04_proof/lemma_vault/"+filepath.Base(n.File) {
		return n.File == "Solution/Vault/"+filepath.Base(n.File)
	}
	if phase == "simplify" && n.LiveSourcePath == "04_proof/"+n.File {
		return true
	}
	return branchPattern.MatchString(n.BranchID) && n.LiveSourcePath == "04_proof/.branches/"+n.BranchID+"/"+n.File
}

func (n ProofNode) validate(phase string) error {
	if !n.StatementRef().valid() || !nonempty(n.Name) || !nonempty(n.Kind) || !nonempty(n.Status) || !validTime(n.UpdatedUTC) {
		return ErrInvalid
	}
	if n.Depth < 0 || n.Depth > 3 || n.SorryCount < 0 || !unique(n.Deps) || !unique(n.ObstructionIDs) || !n.validSource(phase) {
		return ErrInvalid
	}
	if n.BranchID != "" && !branchPattern.MatchString(n.BranchID) {
		return ErrInvalid
	}
	return nil
}

func (g ProofGraph) Validate() error {
	if g.SchemaVersion != ProofGraphSchema || g.GraphVersion < 1 || !nonempty(g.CheckpointEvent) || !nonempty(g.Phase) || g.MaxConcurrentLeanProcs < 0 || g.MaxConcurrentLeanProcs > 3 {
		return ErrInvalid
	}
	nodes := make(map[string]ProofNode, len(g.Nodes))
	for _, n := range g.Nodes {
		if _, exists := nodes[n.ID]; exists || n.validate(g.Phase) != nil {
			return fmt.Errorf("%w: graph node %q", ErrInvalid, n.ID)
		}
		nodes[n.ID] = n
	}
	// Kahn's algorithm also catches missing prerequisites: an unknown ID
	// cannot discharge any edge. Parent pointers are not dependency edges.
	remaining := map[string]int{}
	consumers := map[string][]string{}
	var ready []string
	for id, n := range nodes {
		if n.ParentNodeID != "" {
			parent, ok := nodes[n.ParentNodeID]
			if !ok || n.Depth != parent.Depth+1 {
				return ErrInvalid
			}
		}
		remaining[id] = len(n.Deps)
		if len(n.Deps) == 0 {
			ready = append(ready, id)
		}
		for _, dep := range n.Deps {
			consumers[dep] = append(consumers[dep], id)
		}
	}
	for i := 0; i < len(ready); i++ {
		for _, id := range consumers[ready[i]] {
			remaining[id]--
			if remaining[id] == 0 {
				ready = append(ready, id)
			}
		}
	}
	if len(ready) != len(nodes) {
		return fmt.Errorf("%w: unknown or cyclic prerequisite", ErrInvalid)
	}
	return nil
}

// LeanIndex is the Lean portion of Studio's wire contract. It uses the final
// file name as the key, including for a live, not-yet-vendored module.
type LeanIndex struct {
	Sources map[string]string `json:"sources"`
	Nodes   []LeanNode        `json:"nodes"`
}

// ProjectLeanIndex reads only materialized nodes. A collision between two live
// branches under the same Studio key must never silently select one source.
func (g ProofGraph) ProjectLeanIndex(runRoot string) (LeanIndex, error) {
	if err := g.Validate(); err != nil {
		return LeanIndex{}, err
	}
	root, err := PinDir(runRoot)
	if err != nil {
		return LeanIndex{}, err
	}
	defer root.Close()
	idx := LeanIndex{Sources: map[string]string{}, Nodes: []LeanNode{}}
	for _, n := range g.Nodes {
		if n.File == "" {
			continue
		}
		data, err := root.ReadFile(n.LiveSourcePath, maxArtifact)
		if err != nil {
			return LeanIndex{}, err
		}
		if err := idx.add(n, data); err != nil {
			return LeanIndex{}, err
		}
	}
	return idx, root.Verify()
}

func (idx *LeanIndex) add(n ProofNode, data []byte) error {
	lines := bytes.Count(data, []byte{'\n'})
	if len(data) > 0 && data[len(data)-1] != '\n' {
		lines++
	}
	if !utf8.Valid(data) || digest(data) != n.SourceSHA256 || n.End > lines {
		return fmt.Errorf("%w: source digest or span", ErrInvalid)
	}
	if prior, ok := idx.Sources[n.File]; ok && prior != string(data) {
		return fmt.Errorf("%w: ambiguous live source", ErrInvalid)
	}
	idx.Sources[n.File] = string(data)
	ln := n.LeanNode
	ln.Deps = slices.Clone(n.Deps)
	idx.Nodes = append(idx.Nodes, ln)
	return nil
}
