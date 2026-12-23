---
name: territory-dossier
description: Assemble the Territory Dossier, compile its canonical English paper, write its mandatory Russian companion explainer (EXPLAINER_RU.md), and prepare local study exports without publishing.
---

# Close a territory, not just a theorem

**Checklist: seven artifacts.** In the paper directory collect:

1. `theory.md`: general theorem, constructive algorithm, information set,
   both `[L, U]` witnesses and a runnable checker.
2. `necessity.md`: one ablation per assumption with a minimal replayable
   witness, or a stronger proved child that removes it.
3. `phase.csv` and `fig_phase_map.pdf`: regime and efficiency by structure
   and method, including residual, solver cost and unresolved cases.
4. `boundaries.md`: where transfer is justified, where it fails, and which
   simpler policies suffice.
5. `main.tex`, bibliography and `main.pdf`: canonical academic English, all
   anchors resolved, both referee receipts and a visual audit for this PDF hash.
6. `frontier_spawns/`: **2-4** ranked child YAML specs. Each cites its parent
   and boundary witness and supplies a question, taxonomy, model, exact
   certificates, anchored sources, budget and termination test for Stage 0.
7. `EXPLAINER_RU.md`: mandatory concise, plain-Russian companion guide
   delivered alongside every finished paper (`main.pdf`). It must explain in
   plain language: (a) why the problem matters and what gap it fills; (b) the
   core results and exact quantitative takeaways; (c) a guide to every figure
   and main table; (d) a page-by-page reading map (what to read in 10 minutes
   vs. what lives in the appendices); and (e) honest scope boundaries (what is
   formally/numerically certified vs. what remains open). Both the mandatory
   `EXPLAINER_RU.md` and any optional Russian draft or translation prepared
   from the canonical English paper must follow the domain EN-RU terminology
   glossary (e.g., `domains/ogu_aro/GLOSSARY_EN_RU.md`) so mathematical terms
   stay consistent.

From the repository root set `paper` and `topic` to the approved manuscript
directory and English guide topic. Compile in a disposable copy:

```sh
set -eu
: "${paper:?set the paper directory}" "${topic:?set the guide topic}"
out=$(mktemp -d)
cp -R "$paper" "$out/manuscript"
(cd "$out/manuscript"
 for f in theory.md necessity.md phase.csv fig_phase_map.pdf boundaries.md main.tex EXPLAINER_RU.md; do test -s "$f"; done
 set -- frontier_spawns/*.yaml
 test "$#" -ge 2 && test "$#" -le 4 || exit 1
 for f in "$@"; do test -s "$f"; done
 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
 bibtex main
 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
 pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
 if grep -Ei 'undefined (references|citations)|Citation .* undefined|Reference .* undefined' main.log; then exit 1; fi)
```

Have the panel apply `siam-referee` to the newly built PDF. After acceptance,
prepare **local** LearnHarness v0.7.0 and NotebookLM exports. For NotebookLM
provide the reviewed manuscript and readable dossier sources, not a recursive
dump of the corpus. Inspect distribution rights and include only cleared pages.

```sh
python3 -B -m learn.build_pack "$topic" --out-dir "$out/learn" --json
python3 -B -m learn.push_to_lh push "$topic" --dry-run --json
mkdir "$out/notebooklm"
for f in main.pdf EXPLAINER_RU.md theory.md necessity.md boundaries.md fig_phase_map.pdf phase.csv; do
  cp "$out/manuscript/$f" "$out/notebooklm/"
done
(cd "$out/notebooklm" && sha256sum main.pdf EXPLAINER_RU.md theory.md necessity.md boundaries.md fig_phase_map.pdf phase.csv > SHA256SUMS)
```

**Failure modes:** a missing artifact, unsupported theorem, unresolved
citation, unexplained bound or clipped figure blocks closure. A pack build is
not an upload. No automatic publishing, LearnHarness import, or `attested`;
those require separate human authorization.
