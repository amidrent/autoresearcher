package studio

import (
	"path"
	"strconv"
	"strings"

	"autoresearcher/internal/pipeline"
)

// Resolve only names from the scanner's inventory. In particular, never strip
// an unknown directory and silently bind the anchor to a different artifact.
func (r *snapshot) artifactPath(name string) string {
	if r.Files[name] != "" {
		return name
	}
	if file := documentPath(name); file != "" {
		return file
	}
	for _, stage := range stageFiles {
		for _, file := range stage {
			if path.Base(file) == name {
				return file
			}
		}
	}
	return ""
}

func (r *snapshot) declarationPath(id string) string {
	var inFile string
	if file, name, ok := strings.Cut(id, ":"); ok {
		inFile = r.artifactPath(file)
		if inFile == "" {
			return ""
		}
		id = name
	}
	var found string
	for _, node := range r.lean.Nodes {
		if node.ID != id && node.Name != id {
			continue
		}
		file := documentPath(node.File)
		if inFile != "" && file != inFile {
			continue
		}
		if found != "" { // Ambiguous short name.
			return ""
		}
		found = file
	}
	return found
}

func (r *snapshot) anchorPath(anchor string) string {
	target, _, _ := strings.Cut(anchor, "#")
	if label, ok := strings.CutPrefix(target, "claim:"); ok && label != "" {
		return claimsFile
	}
	// Older clients use e.g. Challenge.lean:3 instead of #L3.
	name, _, _ := strings.Cut(target, ":")
	if file := r.artifactPath(name); file != "" {
		return file
	}
	return r.declarationPath(target)
}

func (r *snapshot) matchesFile(file, revision string) bool {
	if revision == "" || r.Files[file] != revision || r.bad[file] {
		return false
	}
	if documentPaths[path.Base(file)] == file || strings.HasSuffix(file, ".lean") {
		return !r.docConflict(file)
	}
	return true
}

func (r *snapshot) matchesRevision(anchor, revision string) bool {
	target, _, _ := strings.Cut(anchor, "#")
	if value, ok := strings.CutPrefix(target, "stage:"); ok {
		stage, err := strconv.Atoi(value)
		return err == nil && r.matchesStage(stage, revision)
	}
	return r.matchesFile(r.anchorPath(target), revision)
}

func (r *snapshot) matchesStage(stage int, revision string) bool {
	if stage < 1 || stage > len(stageFiles) || revision == "" || r.Stages[stage-1] == "invalid" {
		return false
	}
	if r.Fingerprints[stage] == revision {
		return true
	}
	prefix := path.Dir(stageFiles[stage-1][0]) + "/"
	for file := range r.Files {
		if strings.HasPrefix(file, prefix) && r.matchesFile(file, revision) {
			return true
		}
	}
	return false
}

// An explicit anchor is authoritative. A declaration may further narrow a
// Lean anchor, but must never rescue a missing path or a different revision.
func (r *snapshot) hintPath(c *pipeline.HintContext) string {
	file := r.anchorPath(c.Anchor)
	if c.Anchor != "" && file == "" {
		return ""
	}
	if c.DeclarationID != "" {
		decl := r.declarationPath(c.DeclarationID)
		if decl == "" || strings.HasSuffix(file, ".lean") && file != decl {
			return ""
		}
		if file == "" {
			file = decl
		}
	}
	if !r.matchesFile(file, c.RevisionSHA256) {
		return ""
	}
	return file
}
