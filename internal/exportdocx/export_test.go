package exportdocx

import (
	"archive/zip"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"autoresearcher/internal/paper"
	"autoresearcher/internal/pipeline"
)

const (
	mathXML   = `<w:p><m:oMath><m:r><m:t>x</m:t></m:r></m:oMath></w:p>`
	bibXML    = `<w:p><w:pPr><w:pStyle w:val="Bibliography"/></w:pPr><w:r><w:t>Sample study (2020).</w:t></w:r></w:p>`
	bibSource = `@article{sample,title={Sample study},year={2020}}`
	pandocPin = "3dd273647f0265cb439f22976d5366a54b071a3783f6fec50838b47fb53d701b"
)

func must(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func load(t *testing.T, path string) []byte {
	t.Helper()
	data, err := os.ReadFile(path)
	must(t, err)
	return data
}

func sum(data []byte) string { return fmt.Sprintf("%x", sha256.Sum256(data)) }

func paragraph(runs ...string) string {
	return `<w:p><w:r><w:t>` + strings.Join(runs, `</w:t></w:r><w:r><w:t>`) + `</w:t></w:r></w:p>`
}

func parts(body string) map[string]string {
	return map[string]string{
		contentTypes:      `<Types xmlns="` + typesNS + `"><Override PartName="/word/document.xml" ContentType="` + mainContentType + `"/></Types>`,
		rootRelationships: `<Relationships xmlns="` + relsNS + `"><Relationship Id="rId1" Type="` + officeDocument + `" Target="word/document.xml"/></Relationships>`,
		mainDocument:      `<w:document xmlns:w="` + wordNS + `" xmlns:m="` + mathNS + `"><w:body>` + body + `</w:body></w:document>`,
	}
}

func pack(t *testing.T, entries map[string]string) []byte {
	t.Helper()
	var buf bytes.Buffer
	z := zip.NewWriter(&buf)
	for name, s := range entries {
		w, err := z.Create(name)
		must(t, err)
		_, err = io.WriteString(w, s)
		must(t, err)
	}
	must(t, z.Close())
	return buf.Bytes()
}

func TestValidateDocxNativeMath(t *testing.T) {
	for _, body := range []string{
		mathXML,
		`<w:p><m:oMathPara><m:oMath><m:r><m:t>+1</m:t></m:r></m:oMath></m:oMathPara></w:p>`,
		`<w:p><m:oMath><m:nary><m:naryPr><m:chr m:val="∑"/></m:naryPr></m:nary></m:oMath></w:p>`,
		`<w:p><a:oMath xmlns:a="` + mathNS + `"><a:t>z</a:t></a:oMath></w:p>`,
	} {
		v, err := ValidateDocx(pack(t, parts(body)), []byte(`no math here`), nil)
		must(t, err)
		if v.OMMLMathCount != 1 {
			t.Fatalf("expected one equation, got %+v", v)
		}
	}
	for name, body := range map[string]string{
		"no math even without source math": paragraph("x = 1"),
		"wrong namespace":                  `<w:p><m:oMath xmlns:m="urn:wrong"><m:r><m:t>x</m:t></m:r></m:oMath></w:p>`,
		"empty math":                       `<w:p><m:oMath/></w:p>`,
		"empty run":                        `<w:p><m:oMath><m:r><m:t>  </m:t></m:r></m:oMath></w:p>`,
		"empty display":                    `<w:p><m:oMathPara><m:oMathParaPr/></m:oMathPara></w:p>`,
		"non-math atom":                    `<w:p><m:oMath><w:r><w:t>1</w:t></w:r></m:oMath></w:p>`,
		"orphan text":                      `<w:p><m:t>1</m:t></w:p>`,
	} {
		t.Run(name, func(t *testing.T) {
			for _, src := range []string{"plain text", `$x$`} {
				if _, err := ValidateDocx(pack(t, parts(body)), []byte(src), nil); err == nil || !strings.Contains(err.Error(), "OMML") {
					t.Fatalf("invalid math accepted: %v", err)
				}
			}
		})
	}
}

func TestSourceMathDiagnostic(t *testing.T) {
	for src, want := range map[string]bool{
		"% $x$\nplain": false, `\$1`: false, `\verb|$x$|`: false, `\verb*+$x$+`: false,
		`\begin{verbatim} \(x\) \end{verbatim}`: false, `\\$y$`: true, `\% $x$`: true,
		`\verb*|$x$| $y$`: true, `\begin{verbatim*}$x$\end{verbatim*}`: false,
		`\begin{align*} x \end{align*}`: true, "plain % ignored\r\\[x\\]": true, `\(x\)`: true,
	} {
		if got := sourceMath(src); got != want {
			t.Errorf("%q: got %t", src, got)
		}
	}
}

func TestValidateDocxBibliography(t *testing.T) {
	metadata := "% @book{not,}\n" + `@comment{example @article{example,}} @String{word="title"} @PREAMBLE("prefix")`
	heading := `<w:p><w:pPr><w:pStyle w:val="Heading1"/></w:pPr><w:r><w:t>References</w:t></w:r></w:p>`
	for _, src := range []string{bibSource, metadata + "\n@BOOK ( other, title={Other})"} {
		for _, bad := range []string{"", heading, heading + paragraph("Unrelated prose"), strings.Replace(bibXML, "Sample study (2020).", "References", 1), strings.Replace(bibXML, "Sample study (2020).", " ", 1)} {
			if _, err := ValidateDocx(pack(t, parts(mathXML+bad)), nil, []byte(src)); err == nil {
				t.Errorf("accepted missing or heading-only bibliography for %q", src)
			}
		}
		v, err := ValidateDocx(pack(t, parts(mathXML+heading+bibXML)), nil, []byte(src))
		must(t, err)
		if v.BibEntryCount != 1 {
			t.Fatal(v)
		}
	}
	_, err := ValidateDocx(pack(t, parts(mathXML+heading)), nil, []byte(metadata))
	must(t, err)
}

func TestValidateDocxCrossReferences(t *testing.T) {
	for file, element := range map[string]string{
		mainDocument: "document", "word/footnotes.xml": "footnotes", "word/endnotes.xml": "endnotes",
		"word/header1.xml": "hdr", "word/footer2.xml": "ftr",
	} {
		t.Run(file, func(t *testing.T) {
			for _, p := range []string{paragraph("Figure ?", "?"), paragraph("Sec.\u00a0?", "?"), paragraph("[", "?]"), paragraph("(?", "?)"), paragraph("Reference source not ", "found"), paragraph("Eq.", "??")} {
				x := parts(mathXML)
				if file == mainDocument {
					x = parts(mathXML + p)
				} else {
					x[file] = `<w:` + element + ` xmlns:w="` + wordNS + `">` + p + `</w:` + element + `>`
				}
				v, err := ValidateDocx(pack(t, x), nil, nil)
				if err == nil || v.UnresolvedRefs != 1 {
					t.Fatalf("missed cross-reference in %s (%s): %+v %v", file, p, v, err)
				}
			}
		})
	}
	for _, label := range strings.Fields("section Sec. theorem Thm. lemma lem. proposition prop. corollary cor. definition def. table tab. figure fig. equation eq. appendix") {
		if !unresolved.MatchString(label + " ??") {
			t.Errorf("missed %s", label)
		}
	}
	_, err := ValidateDocx(pack(t, parts(mathXML+paragraph("Figure ?")+paragraph("? wow??"))), nil, nil)
	must(t, err)
}

func TestValidateDocxCyrillic(t *testing.T) {
	const src = "РАЗ два три ЧЕТЫРЕ пять шесть семь восемь девять десять два\n% другой текст\nи на"
	const nine = "раз два три четыре пять шесть семь восемь девять"
	for _, tc := range []struct {
		source, rendered string
		total, kept      int
		pass             bool
	}{
		{src, nine, 10, 9, true},
		{src, strings.TrimSuffix(nine, " девять"), 10, 8, false},
		{"Модель", "Модели", 1, 0, false},
		{"Е\u0308лка маи\u0306 \U0001e030рка", "ЁЛКА Май арка", 3, 3, true},
		{"\\% тест % текст\n", "тест", 1, 1, true},
		{"то и он", "", 0, 0, true},
	} {
		p := strings.SplitN(tc.rendered, " ", 2)
		v, err := ValidateDocx(pack(t, parts(mathXML+paragraph(strings.Split(p[0], "")...)+paragraph(strings.Join(p[1:], " ")))), []byte(tc.source), nil)
		if (err == nil) != tc.pass || v.CyrillicSourceWords != tc.total || v.CyrillicPreservedWords != tc.kept {
			t.Errorf("%q: %+v %v", tc.source, v, err)
		}
	}
}

func TestValidateDocxPackage(t *testing.T) {
	for name, change := range map[string]func(map[string]string){
		"content types": func(x map[string]string) { delete(x, contentTypes) },
		"rels":          func(x map[string]string) { delete(x, rootRelationships) },
		"document":      func(x map[string]string) { delete(x, mainDocument) },
		"relationship target": func(x map[string]string) {
			x[rootRelationships] = strings.ReplaceAll(x[rootRelationships], mainDocument, "word/draft.xml")
		},
		"external relationship": func(x map[string]string) {
			x[rootRelationships] = strings.ReplaceAll(x[rootRelationships], "Target=", `TargetMode="External" Target=`)
		},
		"content type": func(x map[string]string) {
			x[contentTypes] = strings.ReplaceAll(x[contentTypes], mainContentType, "text/plain")
		},
		"malformed":           func(x map[string]string) { x[mainDocument] = `<w:p>` + x[mainDocument] },
		"two roots":           func(x map[string]string) { x[mainDocument] += x[mainDocument] },
		"bad UTF8":            func(x map[string]string) { x[mainDocument] += "\xff" },
		"replacement":         func(x map[string]string) { x[mainDocument] = parts(mathXML + paragraph("\ufffd"))[mainDocument] },
		"entity":              func(x map[string]string) { x[mainDocument] = parts(mathXML + paragraph("&#xfffd;"))[mainDocument] },
		"attribute entity":    func(x map[string]string) { x[mainDocument] = parts(mathXML + `<w:p w:id="&#xfffd;"/>`)[mainDocument] },
		"duplicate attribute": func(x map[string]string) { x[mainDocument] = parts(mathXML + `<w:p w:id="1" w:id="2"/>`)[mainDocument] },
		"escape":              func(x map[string]string) { x["../a"] = "a" },
		"duplicate part":      func(x map[string]string) { x["Word/Document.xml"] = x[mainDocument] },
		"deep": func(x map[string]string) {
			x[mainDocument] = parts(strings.Repeat("<a>", 300) + mathXML + strings.Repeat("</a>", 300))[mainDocument]
		},
	} {
		t.Run(name, func(t *testing.T) {
			x := parts(mathXML)
			change(x)
			if _, err := ValidateDocx(pack(t, x), nil, nil); err == nil {
				t.Fatal("accepted invalid DOCX")
			}
		})
	}
	if _, err := ValidateDocx([]byte("not a zip"), nil, nil); err == nil {
		t.Fatal("non-ZIP accepted")
	}
}

func TestValidateDocxZipBomb(t *testing.T) {
	// Valid deflate stream under the compressed cap, over the aggregate cap.
	x := parts(mathXML)
	x["word/media/oversized.xml"] = strings.Repeat("x", maxDocx+1)
	bomb := pack(t, x)
	if len(bomb) >= maxDocx {
		t.Fatal("test did not compress")
	}
	if _, err := ValidateDocx(bomb, nil, nil); err == nil || !strings.Contains(err.Error(), "oversized") {
		t.Fatalf("accepted zip bomb: %v", err)
	}
}

func testBundle() pipeline.ExportBundle {
	tex := []byte(`\documentclass{article}
\begin{document}
Точная оценка $x^2+1$ и результат \cite{sample}.
\end{document}`)
	return pipeline.ExportBundle{
		RunID: "example", EffectiveVerdict: paper.ReadyForArXiv, DecisionSHA256: sum([]byte("decision")),
		FinalRound: 2, BuildMetaSHA256: sum([]byte("build")), PaperTeXSHA256: sum(tex), PaperTeX: tex,
		ReferencesBib: []byte(bibSource), Figures: map[string][]byte{"figure_inputs/charts/test.svg": []byte("<svg/>")},
	}
}

func exampleDocx(t *testing.T) []byte {
	return pack(t, parts(mathXML+bibXML+paragraph("Точная оценка и результат")))
}

func testOptions(t *testing.T) ExportOptions {
	t.Helper()
	run := t.TempDir()
	must(t, os.Mkdir(filepath.Join(run, "empty"), 0700))
	must(t, os.WriteFile(filepath.Join(run, "evidence"), []byte("unchanged"), 0600))
	return ExportOptions{RunDir: run, Out: filepath.Join(t.TempDir(), "paper.docx")}
}

func testJob(t *testing.T, o ExportOptions) *job {
	t.Helper()
	j, err := startExport(o)
	must(t, err)
	t.Cleanup(func() { must(t, j.parent.Close()) })
	return j
}

func stageDocx(w workspace, data []byte) (pandocInfo, error) {
	return pandocInfo{"pandoc fixture", pandocPin}, os.WriteFile(filepath.Join(fdPath(w.out), "staged.docx"), data, 0600)
}

func TestExportPublishesVerifiedBytesAndReceipt(t *testing.T) {
	o, b, data := testOptions(t), testBundle(), exampleDocx(t)
	o.ReferenceDocx = filepath.Join(t.TempDir(), "style.docx")
	must(t, os.WriteFile(o.ReferenceDocx, data, 0600))
	must(t, os.WriteFile(o.Out, []byte("old output"), 0600))
	old, err := os.Open(o.Out)
	must(t, err)
	defer old.Close()
	o.runPandoc = func(ctx context.Context, w workspace) (pandocInfo, error) {
		deadline, ok := ctx.Deadline()
		if !ok || time.Until(deadline) > 120*time.Second || !w.bibliography || w.reference == nil {
			t.Fatal("missing conversion bounds or inputs")
		}
		for _, f := range []*os.File{w.in, w.out} {
			info, err := f.Stat()
			must(t, err)
			if !info.IsDir() || info.Mode().Perm() != 0700 {
				t.Fatal("unprotected scratch directory")
			}
		}
		entries, err := w.in.ReadDir(-1)
		must(t, err)
		if len(entries) != 3 || !bytes.Equal(load(t, fdPath(w.reference)), data) {
			t.Fatal("incorrect staging inventory or mutable reference")
		}
		inputs := maps.Clone(b.Figures)
		inputs["paper.tex"], inputs["references.bib"] = b.PaperTeX, b.ReferencesBib
		for name, want := range inputs {
			if !bytes.Equal(load(t, filepath.Join(fdPath(w.in), name)), want) {
				t.Fatalf("wrong bytes for %s", name)
			}
		}
		return stageDocx(w, data)
	}
	j := testJob(t, o)
	must(t, os.WriteFile(o.ReferenceDocx, []byte("later template"), 0600))
	r, err := j.finish(t.Context(), b)
	must(t, err)
	st, err := os.Stat(o.Out)
	must(t, err)
	prior, err := io.ReadAll(old)
	must(t, err)
	if !bytes.Equal(load(t, o.Out), data) || st.Mode().Perm() != 0644 || string(prior) != "old output" {
		t.Fatal("publication was not an atomic 0644 replacement")
	}
	want := ExportReceipt{"ar.export_docx.v1", b.RunID, b.EffectiveVerdict, b.DecisionSHA256, 2, b.BuildMetaSHA256,
		b.PaperTeXSHA256, sum(data), 1, 1, 3, 3, 0, true, "pandoc fixture", pandocPin}
	if r != want {
		t.Fatalf("receipt mismatch: %+v", r)
	}
	raw, err := json.Marshal(r)
	must(t, err)
	var obj map[string]any
	must(t, json.Unmarshal(raw, &obj))
	keys := strings.Fields("schema_version run_id effective_verdict decision_sha256 final_round build_meta_sha256 paper_tex_sha256 docx_sha256 omml_math_count bib_entry_count cyrillic_source_words cyrillic_preserved_words unresolved_refs run_dir_unchanged pandoc_version pandoc_sha256")
	if len(obj) != len(keys) {
		t.Fatalf("extra receipt fields: %s", raw)
	}
	for _, k := range keys {
		if _, ok := obj[k]; !ok {
			t.Fatalf("missing receipt field %q", k)
		}
	}
}

func TestExportRefusesUnsafePaths(t *testing.T) {
	o := testOptions(t)
	dir := filepath.Dir(o.Out)
	alias, link := filepath.Join(dir, "alias"), filepath.Join(dir, "link.docx")
	must(t, os.Symlink(o.RunDir, alias))
	must(t, os.Symlink(filepath.Join(o.RunDir, "evidence"), link))
	folder := filepath.Join(dir, "folder.docx")
	must(t, os.Mkdir(folder, 0700))
	for _, name := range []string{"", o.RunDir, filepath.Join(o.RunDir, "paper.docx"), filepath.Join(alias, "paper.docx"), link, folder, o.Out + ".zip"} {
		bad := o
		bad.Out = name
		if j, err := startExport(bad); err == nil {
			j.parent.Close()
			t.Fatalf("accepted output %q", name)
		}
	}
	for _, name := range []string{link, folder, filepath.Join(o.RunDir, "evidence"), filepath.Join(alias, "evidence")} {
		bad := o
		bad.ReferenceDocx = name
		if j, err := startExport(bad); err == nil {
			j.parent.Close()
			t.Fatalf("accepted template %q", name)
		}
	}
	if _, err := Export(t.Context(), o); !errors.Is(err, pipeline.ErrVerdictNotExportable) {
		t.Fatalf("unsealed run: %v", err)
	}
	if _, err := os.Lstat(o.Out); !os.IsNotExist(err) {
		t.Fatal("failed verification published output")
	}
}

func TestSnapshotRunTreeDoesNotFollowSymlinks(t *testing.T) {
	o := testOptions(t)
	must(t, os.Symlink(o.Out, filepath.Join(o.RunDir, "outside")))
	must(t, os.Symlink(".", filepath.Join(o.RunDir, "loop")))
	before, err := snapshotRunTree(o.RunDir)
	must(t, err)
	if len(before) != 5 || !before["empty"].mode.IsDir() || before["outside"].content != o.Out || before["loop"].content != "." || before["evidence"].content != sum([]byte("unchanged")) {
		t.Fatal("incomplete run tree snapshot", before)
	}
	must(t, os.WriteFile(o.Out, []byte("outside"), 0600))
	after, err := snapshotRunTree(o.RunDir)
	must(t, err)
	if !maps.Equal(before, after) {
		t.Fatal("followed an external symlink")
	}
}

func TestExportNoPublicationOnFailure(t *testing.T) {
	for _, reason := range []string{"drift", "drift with prior output", "directory drift", "symlink drift", "invalid docx", "staging alias", "runner failure", "swapped parent", "swapped destination"} {
		t.Run(reason, func(t *testing.T) {
			o := testOptions(t)
			parent := filepath.Dir(o.Out)
			old := reason == "drift with prior output" || reason == "invalid docx"
			if old {
				must(t, os.WriteFile(o.Out, []byte("prior"), 0600))
			}
			o.runPandoc = func(_ context.Context, w workspace) (pandocInfo, error) {
				switch reason {
				case "drift", "drift with prior output":
					must(t, os.WriteFile(filepath.Join(o.RunDir, "evidence"), []byte("different"), 0600))
				case "directory drift":
					must(t, os.Mkdir(filepath.Join(o.RunDir, "added"), 0700))
				case "symlink drift":
					must(t, os.Symlink("absent", filepath.Join(o.RunDir, "added")))
				case "invalid docx":
					return stageDocx(w, pack(t, parts(paragraph("missing math"))))
				case "staging alias":
					return pandocInfo{}, os.Symlink(o.Out, filepath.Join(fdPath(w.out), "staged.docx"))
				case "runner failure":
					return pandocInfo{}, context.DeadlineExceeded
				case "swapped parent":
					moved := filepath.Join(t.TempDir(), "moved")
					must(t, os.Rename(parent, moved))
					must(t, os.Mkdir(parent, 0700))
				case "swapped destination":
					must(t, os.Symlink(filepath.Join(o.RunDir, "evidence"), o.Out))
				}
				return stageDocx(w, exampleDocx(t))
			}
			j := testJob(t, o)
			if receipt, err := j.finish(t.Context(), testBundle()); err == nil || receipt != (ExportReceipt{}) {
				t.Fatalf("failed open: %+v %v", receipt, err)
			}
			switch {
			case old:
				if string(load(t, o.Out)) != "prior" {
					t.Fatal("modified existing output")
				}
			case reason == "swapped destination":
				if _, err := os.Readlink(o.Out); err != nil || string(load(t, o.Out)) != "unchanged" {
					t.Fatal("published through symlink")
				}
			default:
				if _, err := os.Lstat(o.Out); !os.IsNotExist(err) {
					t.Fatal("published despite failure")
				}
			}
			if debris, err := filepath.Glob(filepath.Join(parent, ".docx-*")); err != nil || len(debris) != 0 {
				t.Fatal("publication debris", debris, err)
			}
		})
	}
}

func TestPandocNarrowingNeverAuthorizesUnapprovedExecutable(t *testing.T) {
	if !slices.Equal(ApprovedPandocSHA256s, []string{pandocPin}) {
		t.Fatal("unexpected approved release list")
	}
	dir := t.TempDir()
	path, other := filepath.Join(dir, "pandoc"), filepath.Join(dir, "new")
	original, replacement := []byte("initial bytes"), []byte("replacement bytes")
	must(t, os.WriteFile(path, original, 0700))
	must(t, os.WriteFile(other, replacement, 0700))
	must(t, os.Rename(other, path))
	for _, pin := range []string{"", sum(original), pandocPin, sum(replacement)} {
		f, _, err := openPandoc(path, pin)
		if err == nil || f != nil || !strings.Contains(err.Error(), "unapproved pandoc SHA-256") {
			t.Fatalf("accepted replaced/unapproved pandoc with pin %q: %v", pin, err)
		}
	}
	must(t, os.Chmod(path, 0775))
	if _, _, err := openPandoc(path, ""); err == nil || !strings.Contains(err.Error(), "unsafe pandoc") {
		t.Fatal("accepted group-writable executable", err)
	}
	must(t, os.Symlink(path, other))
	for _, name := range []string{other, dir} {
		if _, _, err := openPandoc(name, ""); err == nil {
			t.Fatal("accepted symlink or directory")
		}
	}
}

func TestPandocDescriptorBindings(t *testing.T) {
	dir := t.TempDir()
	file := func(name string) *os.File {
		f, err := os.Create(filepath.Join(dir, name))
		must(t, err)
		t.Cleanup(func() { f.Close() })
		return f
	}
	bin := file("pandoc")
	w := workspace{in: file("in"), out: file("out"), reference: file("ref")}
	for _, arg := range []string{"--version", "--to=docx"} {
		cmd := w.command(t.Context(), bin, arg)
		args := strings.Join(cmd.Args, " ")
		if cmd.Path != "/usr/bin/bwrap" || !slices.Equal(cmd.ExtraFiles, []*os.File{bin, w.in, w.out, w.reference}) || strings.Contains(args, dir) {
			t.Fatal("command did not preserve descriptor identity", args)
		}
		for _, token := range []string{"--unshare-net", "--unshare-pid", "--new-session", "--die-with-parent", "--tmpfs /", "--clearenv", "--setenv PATH /usr/bin:/bin", "--setenv HOME /tmp", "--setenv LANG C.UTF-8", "--setenv LC_ALL C.UTF-8", "--ro-bind /usr /usr", "--ro-bind /lib /lib", "--ro-bind /lib64 /lib64", "--ro-bind-fd 3 /opt/bin/pandoc", "--ro-bind-fd 4 /work/in", "--bind-fd 5 /work/out", "--ro-bind-fd 6 /opt/reference.docx", "-- /opt/bin/pandoc " + arg} {
			if !strings.Contains(args, token) {
				t.Errorf("missing %q", token)
			}
		}
	}
}

func testPandocReplacement(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "pandoc")
	system, err := os.Open("/usr/bin/pandoc")
	must(t, err)
	defer system.Close()
	copyFile, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0700)
	must(t, err)
	_, err = io.Copy(copyFile, system)
	must(t, errors.Join(err, copyFile.Close()))
	bin, hash, err := openPandoc(path, pandocPin)
	must(t, err)
	defer bin.Close()
	must(t, os.Rename(path, path+".original"))
	must(t, os.WriteFile(path, []byte("different executable"), 0700))
	if f, _, err := openPandoc(path, hash); f != nil || err == nil || !strings.Contains(err.Error(), "unapproved pandoc SHA-256") {
		t.Fatalf("accepted replacement: %v", err)
	}
	// Rebinding the held descriptor must still run the verified original.
	in, err := os.Open(t.TempDir())
	must(t, err)
	defer in.Close()
	out, err := os.Open(t.TempDir())
	must(t, err)
	defer out.Close()
	w := workspace{in: in, out: out}
	version, err := w.invoke(t.Context(), bin, "--version")
	must(t, err)
	if !bytes.HasPrefix(version, []byte("pandoc 3.1.3\n")) {
		t.Fatal("lost original descriptor after executable replacement")
	}
}

func TestPandocHostSmoke(t *testing.T) {
	if _, err := os.Stat("/usr/bin/pandoc"); errors.Is(err, os.ErrNotExist) {
		t.Skip("system pandoc absent in offline L1 image")
	} else {
		must(t, err)
	}
	t.Run("executable replacement", testPandocReplacement)
	if f, _, err := openPandoc("/usr/bin/pandoc", strings.Repeat("0", 64)); err == nil || f != nil || !strings.Contains(err.Error(), "--pandoc-sha256") {
		t.Fatalf("approved binary accepted the wrong pin: %v", err)
	}
	o := testOptions(t)
	o.PandocSHA256 = pandocPin
	for range 2 {
		j := testJob(t, o)
		r, err := j.finish(t.Context(), testBundle())
		var exit *exec.ExitError
		if errors.As(err, &exit) {
			t.Fatalf("%v: %s", err, exit.Stderr)
		}
		must(t, err)
		if r.PandocSHA256 != pandocPin || r.PandocVersion != "pandoc 3.1.3" || r.DocxSHA256 != sum(load(t, o.Out)) || !r.RunDirUnchanged || r.OMMLMathCount < 1 || r.BibEntryCount < 1 || r.CyrillicSourceWords != 3 || r.CyrillicPreservedWords != 3 || r.UnresolvedRefs != 0 {
			t.Fatalf("invalid real pandoc receipt: %+v", r)
		}
		o.ReferenceDocx, o.Out = o.Out, filepath.Join(t.TempDir(), "styled.docx")
	}
}
