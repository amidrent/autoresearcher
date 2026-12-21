package exportdocx

import (
	"archive/zip"
	"bytes"
	"encoding/xml"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"regexp"
	"strings"
	"unicode"
	"unicode/utf8"

	"autoresearcher/internal/tablecheck"
)

const (
	maxDocx           = 64 << 20
	wordNS            = "http://schemas.openxmlformats.org/wordprocessingml/2006/main"
	mathNS            = "http://schemas.openxmlformats.org/officeDocument/2006/math"
	typesNS           = "http://schemas.openxmlformats.org/package/2006/content-types"
	relsNS            = "http://schemas.openxmlformats.org/package/2006/relationships"
	officeDocument    = "http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument"
	mainContentType   = "application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"
	mainDocument      = "word/document.xml"
	contentTypes      = "[Content_Types].xml"
	rootRelationships = "_rels/.rels"
)

var (
	wordPart   = regexp.MustCompile(`^word/(document|footnotes|endnotes|header[^/]*|footer[^/]*)\.xml$`)
	unresolved = regexp.MustCompile(`(?i)\[\?\]|\(\?\?\)|reference source not found|\b(?:section|sec\.|theorem|thm\.|lemma|lem\.|proposition|prop\.|corollary|cor\.|definition|def\.|table|tab\.|figure|fig\.|equation|eq\.|appendix)[\s\p{Zs}]*\?\?`)
)

// Validation counts rendered content, not source-level expectations.
type Validation struct {
	OMMLMathCount, BibEntryCount, UnresolvedRefs int
	CyrillicSourceWords, CyrillicPreservedWords  int
}

// ValidateDocx checks exactly the in-memory package that will be published.
func ValidateDocx(docx, paperTeX, referencesBib []byte) (Validation, error) {
	var v Validation
	parts, err := readPackage(docx)
	if err != nil {
		return v, err
	}
	if err := validateManifest(parts); err != nil {
		return v, err
	}
	words := make(map[string]bool)
	cyrillicWords(tablecheck.UncommentTeX(string(paperTeX)), func(w string) { words[w] = false })
	v.CyrillicSourceWords = len(words)
	for name, raw := range parts {
		if m := wordPart.FindStringSubmatch(name); m != nil {
			s := wordScanner{v: &v, words: words, main: name == mainDocument}
			if err := s.scan(m[1], raw); err != nil {
				return v, fmt.Errorf("%s: %w", name, err)
			}
		}
	}
	switch {
	case v.OMMLMathCount == 0:
		return v, fmt.Errorf("missing non-empty native OMML math (source math detected: %t)", sourceMath(string(paperTeX)))
	case v.BibEntryCount == 0 && hasBibEntry(string(referencesBib)):
		return v, errors.New("missing rendered bibliography entries")
	case v.UnresolvedRefs != 0:
		return v, errors.New("unresolved cross-reference")
	case v.CyrillicPreservedWords*10 < v.CyrillicSourceWords*9:
		return v, errors.New("less than 90% of Cyrillic source words preserved")
	}
	return v, nil
}

// Charge even unreferenced entries against a single expansion budget. Read
// through EOF to check actual length and CRC, not just central directory data.
func readPackage(data []byte) (map[string][]byte, error) {
	if len(data) > maxDocx {
		return nil, errors.New("oversized DOCX")
	}
	z, err := zip.NewReader(bytes.NewReader(data), int64(len(data)))
	if err != nil {
		return nil, err
	}
	if len(z.File) > 8192 {
		return nil, errors.New("too many DOCX parts")
	}
	seen := map[string]bool{}
	parts := map[string][]byte{}
	remaining := uint64(maxDocx)
	for _, f := range z.File {
		name := strings.TrimSuffix(f.Name, "/")
		key := strings.ToLower(name)
		if !fs.ValidPath(name) || strings.ContainsAny(name, "\\\x00") || seen[key] || f.UncompressedSize64 > remaining {
			return nil, errors.New("unsafe, duplicate or oversized DOCX part")
		}
		seen[key] = true
		remaining -= f.UncompressedSize64
		if f.FileInfo().IsDir() && f.UncompressedSize64 == 0 {
			continue
		}
		if !f.Mode().IsRegular() {
			return nil, errors.New("non-regular DOCX part")
		}
		raw, err := readPart(f)
		if err != nil {
			return nil, err
		}
		if name == contentTypes || name == rootRelationships || wordPart.MatchString(name) {
			parts[name] = raw
		}
	}
	return parts, nil
}

func readPart(f *zip.File) ([]byte, error) {
	r, err := f.Open()
	if err != nil {
		return nil, err
	}
	defer r.Close()
	raw, err := io.ReadAll(io.LimitReader(r, int64(f.UncompressedSize64)+1))
	if err != nil || uint64(len(raw)) != f.UncompressedSize64 {
		return nil, errors.New("invalid DOCX part data")
	}
	return raw, nil
}

func attr(e xml.StartElement, ns, key string) string {
	for _, a := range e.Attr {
		if a.Name.Space == ns && a.Name.Local == key {
			return a.Value
		}
	}
	return ""
}

// encoding/xml permits multiple top-level elements. Enforce a single root,
// bounded depth, UTF-8 and no replacement characters (including entities).
func scanXML(raw []byte, root xml.Name, visit func(xml.Token, xml.Name) error) error {
	if !utf8.Valid(raw) || bytes.ContainsRune(raw, utf8.RuneError) {
		return errors.New("invalid UTF-8 or replacement character")
	}
	dec := xml.NewDecoder(bytes.NewReader(bytes.TrimPrefix(raw, []byte("\xef\xbb\xbf"))))
	var stack []xml.Name
	seen := false
	for {
		tok, err := dec.Token()
		if err == io.EOF && seen && len(stack) == 0 {
			return nil
		}
		if err != nil {
			return err
		}
		var parent xml.Name
		if len(stack) > 0 {
			parent = stack[len(stack)-1]
		}
		switch t := tok.(type) {
		case xml.StartElement:
			if len(stack) >= 256 || len(stack) == 0 && (seen || t.Name != root) {
				return errors.New("invalid XML root or nesting")
			}
			if err := checkAttributes(t); err != nil {
				return err
			}
			seen = true
			stack = append(stack, t.Name)
		case xml.EndElement:
			stack = stack[:len(stack)-1]
		case xml.CharData:
			if bytes.ContainsRune(t, utf8.RuneError) || len(stack) == 0 && len(bytes.TrimSpace(t)) != 0 {
				return errors.New("invalid XML text")
			}
		case xml.Directive:
			return errors.New("unsupported XML directive")
		}
		if err := visit(tok, parent); err != nil {
			return err
		}
	}
}

func checkAttributes(e xml.StartElement) error {
	seen := make(map[xml.Name]bool, len(e.Attr))
	for _, a := range e.Attr {
		if seen[a.Name] || strings.ContainsRune(a.Value, utf8.RuneError) {
			return errors.New("duplicate or invalid XML attribute")
		}
		seen[a.Name] = true
	}
	return nil
}

func validateManifest(parts map[string][]byte) error {
	if len(parts[mainDocument]) == 0 {
		return errors.New("missing word/document.xml")
	}
	for name, root := range map[string]xml.Name{
		contentTypes: {Space: typesNS, Local: "Types"}, rootRelationships: {Space: relsNS, Local: "Relationships"},
	} {
		links := 0
		err := scanXML(parts[name], root, func(tok xml.Token, parent xml.Name) error {
			e, ok := tok.(xml.StartElement)
			if !ok || parent != root || e.Name.Space != root.Space {
				return nil
			}
			if name == contentTypes && e.Name.Local == "Override" && attr(e, "", "PartName") == "/"+mainDocument {
				if attr(e, "", "ContentType") != mainContentType {
					return errors.New("wrong document content type")
				}
				links++
			}
			if name == rootRelationships && e.Name.Local == "Relationship" && attr(e, "", "Type") == officeDocument {
				mode := attr(e, "", "TargetMode")
				if strings.TrimPrefix(attr(e, "", "Target"), "/") != mainDocument || mode != "" && mode != "Internal" {
					return errors.New("invalid main document relationship")
				}
				links++
			}
			return nil
		})
		if err != nil || links != 1 {
			return fmt.Errorf("missing or invalid %s", name)
		}
	}
	return nil
}

type wordScanner struct {
	v                     *Validation
	words                 map[string]bool
	main, inBody, sawBody bool
	paragraph             *strings.Builder
	style                 string
	mathDepth             int
	atom                  bool
}

func (s *wordScanner) scan(name string, raw []byte) error {
	switch {
	case strings.HasPrefix(name, "header"):
		name = "hdr"
	case strings.HasPrefix(name, "footer"):
		name = "ftr"
	}
	err := scanXML(raw, xml.Name{Space: wordNS, Local: name}, s.visit)
	if err == nil && s.main && !s.sawBody {
		return errors.New("missing Word document body")
	}
	return err
}

func (s *wordScanner) visit(token xml.Token, parent xml.Name) error {
	switch t := token.(type) {
	case xml.StartElement:
		return s.start(t, parent)
	case xml.CharData:
		if parent.Space == wordNS && parent.Local == "t" && s.paragraph != nil {
			s.paragraph.Write(t)
		}
		if s.mathDepth > 0 && parent.Space == mathNS && len(bytes.TrimSpace(t)) > 0 {
			switch parent.Local {
			case "t", "r", "chr", "op", "operator":
				s.atom = true
				s.preserve(string(t))
			}
		}
	case xml.EndElement:
		s.end(t.Name)
	}
	return nil
}

func (s *wordScanner) start(e xml.StartElement, parent xml.Name) error {
	if s.main && e.Name == (xml.Name{Space: wordNS, Local: "body"}) {
		if s.sawBody || parent != (xml.Name{Space: wordNS, Local: "document"}) {
			return errors.New("invalid Word document body")
		}
		s.sawBody, s.inBody = true, true
	}
	if s.main && !s.inBody {
		return nil
	}
	switch e.Name.Space {
	case wordNS:
		switch e.Name.Local {
		case "p":
			if s.paragraph != nil {
				return errors.New("nested Word paragraph")
			}
			s.paragraph, s.style = new(strings.Builder), ""
		case "pStyle":
			if s.paragraph != nil && parent == (xml.Name{Space: wordNS, Local: "pPr"}) {
				s.style = strings.ToLower(attr(e, wordNS, "val"))
			}
		}
	case mathNS:
		if e.Name.Local == "oMath" || e.Name.Local == "oMathPara" {
			s.mathDepth++
		}
		if s.mathDepth > 0 && e.Name.Local == "chr" && strings.TrimSpace(attr(e, mathNS, "val")) != "" {
			s.atom = true
		}
	}
	return nil
}

func (s *wordScanner) end(name xml.Name) {
	if s.main && !s.inBody {
		return
	}
	if name.Space == mathNS && (name.Local == "oMath" || name.Local == "oMathPara") {
		s.mathDepth--
		// A display equation normally wraps an oMath in an oMathPara.
		if s.mathDepth == 0 && s.atom {
			if s.main {
				s.v.OMMLMathCount++
			}
			s.atom = false
		}
	}
	if name.Space != wordNS {
		return
	}
	switch name.Local {
	case "body":
		s.inBody = false
	case "p":
		text := s.paragraph.String()
		s.paragraph = nil
		if unresolved.MatchString(text) {
			s.v.UnresolvedRefs++
		}
		if s.main && bibliographyParagraph(s.style, text) {
			s.v.BibEntryCount++
		}
		s.preserve(text)
	}
}

func (s *wordScanner) preserve(text string) {
	if s.v.CyrillicPreservedWords == len(s.words) {
		return
	}
	cyrillicWords(text, func(w string) {
		if found, source := s.words[w]; source && !found {
			s.words[w] = true
			s.v.CyrillicPreservedWords++
		}
	})
}

func bibliographyParagraph(style, text string) bool {
	// Citeproc emits an actual Bibliography paragraph for each reference;
	// a section heading or arbitrary following prose is not an entry.
	if style != "bibliography" && style != "bibentry" {
		return false
	}
	label := strings.TrimFunc(strings.ToLower(text), func(r rune) bool { return !unicode.IsLetter(r) })
	switch label {
	case "", "references", "bibliography", "works cited", "литература", "список литературы", "источники":
		return false
	}
	return true
}

var bibStart = regexp.MustCompile(`(?i)@([a-z]+)\s*([{(])`)
var bibKey = regexp.MustCompile(`^\s*[^\s,{}()]+\s*,`)

func hasBibEntry(src string) bool {
	src = tablecheck.UncommentTeX(src)
	for {
		loc := bibStart.FindStringSubmatchIndex(src)
		if loc == nil {
			return false
		}
		kind, open := strings.ToLower(src[loc[2]:loc[3]]), src[loc[4]]
		src = src[loc[1]:]
		if kind != "comment" && kind != "string" && kind != "preamble" && bibKey.MatchString(src) {
			return true
		}
		// Do not treat an example entry nested in @comment as a record.
		src = skipBibBlock(src, open)
	}
}

func skipBibBlock(src string, open byte) string {
	depth := 0
	for i := 0; i < len(src); i++ {
		switch src[i] {
		case '\\':
			i++
		case '{':
			depth++
		case '}':
			if depth == 0 && open == '{' {
				return src[i+1:]
			}
			depth--
		case ')':
			if depth == 0 && open == '(' {
				return src[i+1:]
			}
		}
	}
	return ""
}

var mathToken = regexp.MustCompile(`\\(?:begin\s*\{[^{}]*\}|verb\b\*?|.)|[%$]`)

// Diagnostic only. A missed delimiter must never disable the OMML gate.
func sourceMath(tex string) bool {
	for {
		loc := mathToken.FindStringIndex(tex)
		if loc == nil {
			return false
		}
		cmd := tex[loc[0]:loc[1]]
		tex = tex[loc[1]:]
		switch cmd {
		case "$", `\(`, `\[`:
			return true
		case "%":
			if i := strings.IndexAny(tex, "\r\n"); i >= 0 {
				tex = tex[i+1:]
			} else {
				return false
			}
		case `\verb`, `\verb*`:
			if len(tex) > 0 {
				_, tex, _ = strings.Cut(tex[1:], tex[:1])
			}
		default:
			if _, env, ok := strings.Cut(cmd, "{"); ok {
				env = strings.TrimSuffix(env, "}")
				switch strings.TrimSuffix(env, "*") {
				case "verbatim", "Verbatim", "lstlisting", "minted":
					_, tex, _ = strings.Cut(tex, `\end{`+env+`}`)
				case "math", "displaymath", "equation", "eqnarray", "align", "gather", "multline":
					return true
				}
			}
		}
	}
}

// The module has no general normalization dependency. These are the Unicode
// Cyrillic NFKC compatibility mappings (including superscripts/subscripts)
// and canonical compositions, restricted to the letters counted below.
var modifierLetters = []rune("абвгдежзиклмопрстуфхцчшыэюꚉәіјөүӏабвгдежзиклопсуфхцчшъыґіѕџҫꙑұ")
var compositions = map[[2]rune]rune{
	{'и', '\u0306'}: 'й', {'е', '\u0300'}: 'ѐ', {'е', '\u0308'}: 'ё', {'г', '\u0301'}: 'ѓ',
	{'і', '\u0308'}: 'ї', {'к', '\u0301'}: 'ќ', {'и', '\u0300'}: 'ѝ', {'у', '\u0306'}: 'ў',
	{'ѵ', '\u030f'}: 'ѷ', {'ж', '\u0306'}: 'ӂ', {'а', '\u0306'}: 'ӑ', {'а', '\u0308'}: 'ӓ',
	{'е', '\u0306'}: 'ӗ', {'ә', '\u0308'}: 'ӛ', {'ж', '\u0308'}: 'ӝ', {'з', '\u0308'}: 'ӟ',
	{'и', '\u0304'}: 'ӣ', {'и', '\u0308'}: 'ӥ', {'о', '\u0308'}: 'ӧ', {'ө', '\u0308'}: 'ӫ',
	{'э', '\u0308'}: 'ӭ', {'у', '\u0304'}: 'ӯ', {'у', '\u0308'}: 'ӱ', {'у', '\u030b'}: 'ӳ',
	{'ч', '\u0308'}: 'ӵ', {'ы', '\u0308'}: 'ӹ',
}

func foldLetter(r rune) rune {
	switch r {
	case '\u1d78':
		return 'н'
	case '\ua69c':
		return 'ъ'
	case '\ua69d':
		return 'ь'
	}
	if i := int(r) - 0x1e030; i >= 0 && i < len(modifierLetters) {
		return modifierLetters[i]
	}
	// Includes the historic case-fold variants U+1C80..U+1C88.
	return unicode.ToLower(unicode.ToUpper(r))
}

func cyrillicWords(text string, visit func(string)) {
	var word []rune
	flush := func() {
		if len(word) >= 3 {
			visit(string(word))
		}
		word = word[:0]
	}
	for _, r := range text {
		if r >= 0x300 && r <= 0x36f && len(word) > 0 {
			if r == '\u0340' || r == '\u0341' {
				r -= 0x40 // canonical grave and acute accents
			}
			last := len(word) - 1
			if composed := compositions[[2]rune{word[last], r}]; composed != 0 {
				word[last] = composed
				continue
			}
		}
		if r >= 0x400 {
			c := foldLetter(r)
			if unicode.Is(unicode.Cyrillic, c) && unicode.IsLetter(c) {
				word = append(word, c)
				continue
			}
		}
		flush()
	}
	flush()
}
