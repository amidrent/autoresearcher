package studio

import (
	"fmt"
	"os"
	"testing"

	"autoresearcher/internal/admission"
)

func TestAnnotationRevisionBoundToAnchorHTTP(t *testing.T) {
	a := testAPI(t, true)
	a.x.paper(t)
	r := scanned(t, a.s.scanner, a.x.id)
	post := func(anchor, digest string, want int) {
		t.Helper()
		input := fmt.Sprintf(`{"anchor":%q,"revision_sha256":%q,"body":"Check the boundary."}`, anchor, digest)
		a.call(a.advisor, "POST {run}/annotations", input, want)
	}
	valid := map[string]string{
		"Solution/Core/Main.lean#L3-L4": r.Files[mainSolution],
		mainSolution + "#L3":            r.Files[mainSolution],
		"Challenge.lean:3":              r.Files[admission.ChallengePath],
		"06_paper/paper.tex#L219-L231":  r.Files[texFile],
		"paper.tex":                     r.Files[texFile],
		"claim:thm:1":                   r.Files[claimsFile],
		"DEFENSE_RU.md#sec":             r.Files[defenseFile],
		"stage:6":                       r.Fingerprints[6],
	}
	for anchor, digest := range valid {
		post(anchor, digest, 201)
		post(anchor, r.Files[formalReport], 409)
	}
	post("Solution/Core/Main.lean#L3", r.Files[admission.ChallengePath], 409)
	post("06_paper/paper.tex#L219", r.Fingerprints[6], 409)
	post("other/paper.tex", r.Files[texFile], 409)
	post("claim:thm:1", r.Files[texFile], 409)
	// Preserve the old bytes elsewhere in the run: a digest-only search would
	// still accept a note attached to the stale defense revision.
	a.x.write(t, barrierFile, string(r.raw[defenseFile]))
	a.x.write(t, defenseFile, "Replacement defense")
	post("DEFENSE_RU.md#sec", r.Files[defenseFile], 409)
	post("DEFENSE_RU.md#sec", a.x.digest(t, defenseFile), 201)
	notes := decodeResponse[[]Annotation](t, a.call(a.owner, "GET {run}/annotations", "", 200))
	equal(t, len(notes), len(valid)+1)
}

func TestLeanRevisionUsesCurrentUnverifiedSource(t *testing.T) {
	a := testAPI(t, true)
	const file = "Solution/Main.lean"
	a.x.write(t, "04_proof/"+file, "theorem result : True := by sorry\r\n-- session_id\r\n")
	before := a.x.digest(t, "04_proof/"+file)
	w := a.call(a.advisor, "GET {run}/lean", "", 200)
	noLeak(t, w.Body.Bytes())
	idx := decodeResponse[LeanIndex](t, w)
	equal(t, len(idx.FileDigests), len(idx.Sources))
	equal(t, idx.FileDigests["Challenge.lean"], a.x.digest(t, admission.ChallengePath))
	equal(t, idx.FileDigests[file], before)
	equal(t, idx.Sources[file], "theorem result : True := by sorry\r\n-- \r\n")
	var found bool
	for _, n := range idx.Nodes {
		if n.File == file && n.ID == "result" {
			found = n.HasSorry
		}
	}
	equal(t, found, true)
	a.x.write(t, "04_proof/"+file, "theorem result : True := by trivial\n")
	next := decodeResponse[LeanIndex](t, a.call(a.advisor, "GET {run}/lean", "", 200))
	equal(t, next.FileDigests[file], sha([]byte(next.Sources[file])))
	for revision, want := range map[string]int{idx.FileDigests[file]: 409, next.FileDigests[file]: 201} {
		data := fmt.Sprintf(`{"anchor":"Solution/Main.lean#L1","revision_sha256":%q,"body":"Try trivial."}`, revision)
		a.call(a.advisor, "POST {run}/annotations", data, want)
	}
}

func TestRevisionResolutionRejectsAmbiguityAndInvalidBindings(t *testing.T) {
	x := newExample(t)
	x.paper(t)
	s := scannerAt(t, x.dir, "")
	r := scanned(t, s, x.id)
	equal(t, r.matchesRevision("stage:5", r.Files[auditFile]), true)
	equal(t, r.matchesRevision("stage:5", r.Files[claimsFile]), false)
	equal(t, r.matchesRevision("stage:07", r.Fingerprints[7]), true)
	equal(t, r.matchesRevision("stage:6", r.Fingerprints[7]), false)
	equal(t, r.matchesRevision("stage:0", r.Files[texFile]), false)
	equal(t, r.matchesRevision("stage:8", ""), false)
	equal(t, r.matchesRevision(exampleTarget, r.Files[mainSolution]), true)
	r.lean.Nodes = append(r.lean.Nodes, LeanNode{ID: "Other.noisy_adr_characterization", Name: "noisy_adr_characterization", File: "Challenge.lean"})
	equal(t, r.declarationPath("noisy_adr_characterization"), "")
	equal(t, r.declarationPath("Solution/Core/Main.lean:noisy_adr_characterization"), mainSolution)
	x.write(t, mainSolution, "theorem changed : True := by trivial")
	r = scanned(t, s, x.id)
	equal(t, r.matchesRevision(mainSolution, r.Files[mainSolution]), false)
	mustOK(t, os.Remove(x.path(mainSolution)))
	equal(t, scanned(t, s, x.id).matchesRevision(mainSolution, r.Files[mainSolution]), false)
}
