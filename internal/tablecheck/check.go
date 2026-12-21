package tablecheck

import (
	"bytes"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"fmt"
	"math/big"
	"os"
	"regexp"
	"slices"
	"strings"
)

const (
	AroBenchProducer = "aro-bench"
	AroBenchLabel    = "tab:aro-bench"
)

var (
	aroCost   = regexp.MustCompile(`^[0-9]+\.[0-9]{4}$`)
	decimal   = regexp.MustCompile(`^[+-]?[0-9]+(\.[0-9]+)?$`)
	tolerance = regexp.MustCompile(`^[0-9]+(\.[0-9]+)?$`)
	integer   = regexp.MustCompile(`^[+-]?[0-9]+$`)
	digest    = regexp.MustCompile(`^[a-f0-9]{64}$`)
	token     = regexp.MustCompile(`[\pL\pN_+./^-]+(,[0-9][\pL\pN_+./^-]*)*`)
	tag       = regexp.MustCompile(`^\s*@metric:([a-zA-Z0-9._-]+)\s*$`)
	tabular   = regexp.MustCompile(`(?s)\\begin\{tabular\}\{(?:@\{\})?([lcr]+)(?:@\{\})?\}(.*?)\\end\{tabular\}`)
	rules     = regexp.MustCompile(`^\s*\\(?:toprule|midrule|bottomrule)\b`)
)

func matches(actual, expected string, r Rule) bool {
	if !decimal.MatchString(actual) || !decimal.MatchString(expected) || r.Abs != "" && !tolerance.MatchString(r.Abs) || r.Rel != "" && !tolerance.MatchString(r.Rel) {
		return false
	}
	a, _ := new(big.Rat).SetString(actual)
	e, _ := new(big.Rat).SetString(expected)
	d := new(big.Rat).Sub(a, e)
	d.Abs(d)
	if r.Abs == "" {
		r.Abs = "0.005"
	}
	abs, _ := new(big.Rat).SetString(r.Abs)
	switch r.Mode {
	case "exact_int":
		return integer.MatchString(actual) && integer.MatchString(expected) && d.Sign() == 0
	case "exact_str":
		return actual == expected
	case "", "abs":
		return d.Cmp(abs) <= 0
	case "rel", "both":
		rel, ok := new(big.Rat).SetString(r.Rel)
		return ok && rel.Sign() > 0 && e.Sign() != 0 && d.Cmp(rel.Mul(rel, e.Abs(e))) <= 0 && (r.Mode != "both" || d.Cmp(abs) <= 0)
	}
	return false
}
func Decode(raw []byte) (Metrics, error) {
	var m Metrics
	if err := json.Unmarshal(raw, &m, jsontext.AllowDuplicateNames(false), json.RejectUnknownMembers(true)); err != nil {
		return m, err
	}
	encoded, err := json.Marshal(m)
	a, b := jsontext.Value(raw).Clone(), jsontext.Value(encoded)
	if err != nil || a.Canonicalize() != nil || b.Canonicalize() != nil || !bytes.Equal(a, b) {
		return m, errors.New("missing, null or malformed metric field")
	}
	return m, nil
}
func Run(path, producer, metrics, label string) error {
	var m Metrics
	if metrics != "" {
		raw, err := os.ReadFile(metrics)
		if err != nil {
			return err
		}
		m, err = Decode(raw)
		if err != nil {
			return err
		}
		if producer != "" && m.Producer != producer {
			return errors.New("producer mismatch")
		}
	} else if produce := builtin(producer); produce != nil {
		m = produce()
	} else {
		return errors.New("provide --metrics or a registered --producer")
	}
	if label != "" && !slices.ContainsFunc(m.Tables, func(t Table) bool { return t.Label == label }) {
		return fmt.Errorf("unknown table %s", label)
	}
	raw, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	return Check(string(raw), m)
}
func sameTable(a, b Table) bool {
	if a.Label != b.Label || !slices.Equal(a.Skip, b.Skip) || len(a.Headers) != len(b.Headers) || len(a.Cells) != len(b.Cells) {
		return false
	}
	for _, h := range b.Headers {
		if !slices.Contains(a.Headers, h) {
			return false
		}
	}
	for _, c := range b.Cells {
		if !slices.Contains(a.Cells, c) {
			return false
		}
	}
	return true
}
func splitLine(line string) (string, string) {
	escaped := false
	for i, c := range line {
		if c == '%' && !escaped {
			return line[:i], line[i+1:]
		}
		escaped = c == '\\' && !escaped
	}
	return line, ""
}

// ValidateAroBenchMetrics closes the inventory before any values reach the
// drafter. Instance is the row key; every other column must have one check.
func ValidateAroBenchMetrics(m Metrics) error {
	if m.Version != "ar.metrics.v1" || m.Producer != AroBenchProducer || !digest.MatchString(m.Digest) || len(m.Tables) != 1 || len(m.Scalars) != 0 {
		return errors.New("invalid ARO metrics inventory")
	}
	t := m.Tables[0]
	headers := [...]string{"Instance", "T", "Gamma", "Static RO", "ADR", "K-Adapt", "C&CG", "OU-ARO"}
	if t.Label != AroBenchLabel || len(t.Skip) != 0 || len(t.Headers) != len(headers) || len(t.Cells) != 6*(len(headers)-1) {
		return errors.New("invalid ARO table dimensions")
	}
	for i, name := range headers {
		if t.Headers[i] != (Header{Col: i + 1, Contains: name}) {
			return fmt.Errorf("invalid ARO header %d", i+1)
		}
	}
	return validateAroCells(t.Cells)
}

func validateAroCells(cells []Cell) error {
	parameters := [...][2]string{
		{"2.0000", "1.0000"}, {"2.0000", "1.5000"}, {"3.0000", "1.5000"},
		{"3.0000", "2.0000"}, {"4.0000", "1.5000"}, {"4.0000", "2.0000"},
	}
	for i, c := range cells {
		row, col := i/7, i%7
		if c.Row != fmt.Sprintf("I%d", row+1) || c.Col != col+2 || c.Rule != (Rule{Mode: "abs", Abs: "0.0005"}) {
			return fmt.Errorf("invalid ARO cell %d", i)
		}
		if !aroCost.MatchString(c.Expected) || col < 2 && c.Expected != parameters[row][col] {
			return fmt.Errorf("invalid ARO value %s column %d", c.Row, c.Col)
		}
	}
	return nil
}

func Check(tex string, m Metrics) error {
	if m.Version != "ar.metrics.v1" || m.Producer == "" || !digest.MatchString(m.Digest) || len(m.Tables)+len(m.Scalars) == 0 {
		return errors.New("invalid metrics identity or empty checks")
	}
	if canonical, ok := BuiltinMetrics(m.Producer); ok {
		if m.Digest != canonical.Digest || !slices.EqualFunc(m.Tables, canonical.Tables, sameTable) || !slices.Equal(m.Scalars, canonical.Scalars) {
			return fmt.Errorf("%s producer parameters differ", m.Producer)
		}
	}
	lines := texLines(tex)
	tags := map[string][]int{}
	for i, line := range lines {
		body, comment := splitLine(line)
		lines[i] = body
		if mt := tag.FindStringSubmatch(comment); mt != nil {
			tags[mt[1]] = append(tags[mt[1]], i)
		}
	}
	clean := strings.Join(lines, "\n")
	if m.Producer == AroBenchProducer {
		if err := ValidateAroBenchMetrics(m); err != nil {
			return err
		}
		labels, err := TableLabels(tex)
		if err != nil || !slices.Equal(labels, []string{AroBenchLabel}) || len(tags) != 0 {
			return errors.New("unexpected ARO table or scalar inventory")
		}
	}
	seen := map[string]bool{}
	for _, t := range m.Tables {
		if seen[t.Label] || t.Label == "" || len(t.Cells) == 0 {
			return errors.New("invalid or repeated table")
		}
		seen[t.Label] = true
		if err := checkTable(clean, t, m.Producer); err != nil {
			return fmt.Errorf("%s: %w", t.Label, err)
		}
	}
	seen = map[string]bool{}
	for _, s := range m.Scalars {
		if seen[s.Name] || s.Name == "" || s.Anchor == "" {
			return errors.New("invalid or repeated scalar")
		}
		seen[s.Name] = true
		scope := ""
		switch s.Type {
		case "comment_tag":
			name := strings.TrimPrefix(strings.TrimPrefix(s.Anchor, "% "), "@metric:")
			if name != s.Name || len(tags[name]) != 1 {
				return fmt.Errorf("%s: expected one metric tag", s.Name)
			}
			for i := tags[name][0]; i < len(lines); i++ {
				if strings.TrimSpace(lines[i]) != "" {
					scope = lines[i]
					break
				}
			}
		case "context_substring":
			if strings.Count(clean, s.Anchor) != 1 {
				return fmt.Errorf("%s: ambiguous or absent context", s.Name)
			}
			for _, line := range lines {
				if strings.Contains(line, s.Anchor) {
					scope = line
				}
			}
		default:
			return errors.New("unknown scalar anchor")
		}
		hits := 0
		for _, v := range token.FindAllString(scope, -1) {
			if matches(strings.TrimSuffix(v, "."), s.Value, s.Rule) {
				hits++
			}
		}
		if hits != 1 {
			return fmt.Errorf("%s: expected one full token %s, got %d", s.Name, s.Value, hits)
		}
	}
	return nil
}
func unwrap(s string) string {
	for {
		s = strings.TrimSpace(s)
		before := s
		for _, pre := range []string{`\textbf{`, `\emph{`} {
			if strings.HasPrefix(s, pre) && strings.HasSuffix(s, "}") {
				s = s[len(pre) : len(s)-1]
			}
		}
		s = strings.TrimSuffix(s, `$^*$`)
		if len(s) >= 2 && strings.HasPrefix(s, "$") && strings.HasSuffix(s, "$") {
			s = s[1 : len(s)-1]
		}
		s = strings.TrimPrefix(s, `\approx`)
		s = strings.TrimSuffix(s, "^*")
		if before == s {
			return s
		}
	}
}

// The literal C\&CG in TeX denotes one C&CG header, not two columns.
func aroColumns(raw string) []string {
	var cols []string
	start := 0
	for i, ch := range raw {
		if ch == '&' && (i == 0 || raw[i-1] != '\\') {
			cols = append(cols, strings.ReplaceAll(raw[start:i], `\&`, "&"))
			start = i + 1
		}
	}
	return append(cols, strings.ReplaceAll(raw[start:], `\&`, "&"))
}

func checkTable(tex string, t Table, producer string) error {
	aro := producer == AroBenchProducer
	star, bsu := producer == "star-convex", producer == "bsu-t1-noisy-adr"
	key := `\label{` + t.Label + `}`
	if strings.Count(tex, key) != 1 {
		return errors.New("missing or ambiguous label")
	}
	pre, post, _ := strings.Cut(tex, key)
	start := strings.LastIndex(pre, `\begin{table}`)
	end := strings.Index(post, `\end{table}`)
	if start < 0 || end < 0 || strings.Contains(pre[start:], `\end{table}`) || strings.Contains(post[:end], `\begin{table}`) {
		return errors.New("bad table scope")
	}
	tabs := tabular.FindAllStringSubmatch(pre[start:]+post[:end], -1)
	if len(tabs) != 1 {
		return errors.New("expected one tabular")
	}
	width := len(tabs[0][1])
	if star && width != 10 {
		return errors.New("expected ten columns")
	}
	var headers [][]string
	rows := map[string][]string{}
	skip := map[string]bool{}
	data := false
	for _, raw := range strings.Split(tabs[0][2], `\\`) {
		if strings.Contains(raw, `\midrule`) {
			data = true
		}
		raw = strings.TrimSpace(rules.ReplaceAllString(raw, ""))
		if raw == "" {
			continue
		}
		var cols []string
		if aro && !data {
			cols = aroColumns(raw)
		} else {
			cols = strings.Split(raw, "&")
		}
		if len(cols) != width {
			return fmt.Errorf("row width %d, expected %d", len(cols), width)
		}
		for j := range cols {
			cols[j] = strings.TrimSpace(cols[j])
		}
		if !data && (star || len(headers) == 0 || cols[0] == "") {
			headers = append(headers, cols)
			continue
		}
		data = true
		k := unwrap(cols[0])
		if aro && cols[0] != fmt.Sprintf("I%d", len(rows)+1) {
			return fmt.Errorf("unexpected ARO row %q", cols[0])
		}
		if k == "" || rows[k] != nil || skip[k] {
			return fmt.Errorf("invalid or duplicate row %q", k)
		}
		if slices.Contains(t.Skip, k) {
			skip[k] = true
			continue
		}
		rows[k] = cols
	}
	if len(headers) == 0 || star && (len(headers) != 2 || len(rows) != 10 || !skip["Slope"]) {
		return errors.New("unexpected header or horizon rows")
	}
	if aro && (len(headers) != 1 || width != 8 || len(rows) != 6) {
		return errors.New("unexpected ARO table dimensions")
	}
	if bsu && (len(headers) != 1 || width != len(t.Headers) || len(rows)*width != len(t.Cells)) {
		return errors.New("unexpected BSU table dimensions")
	}
	names := map[int]string{}
	for _, h := range t.Headers {
		if h.Col < 1 || h.Col > width || h.Contains == "" || !strings.Contains(headers[0][h.Col-1], h.Contains) || (star || bsu || aro) && headers[0][h.Col-1] != h.Contains {
			return fmt.Errorf("header col %d expected %s", h.Col, h.Contains)
		}
		names[h.Col] = h.Contains
	}
	seen := map[struct {
		row string
		col int
	}]bool{}
	for _, c := range t.Cells {
		k := struct {
			row string
			col int
		}{c.Row, c.Col}
		if seen[k] || rows[c.Row] == nil || c.Col < 1 || c.Col > width {
			return fmt.Errorf("duplicate or missing N=%s col %d", c.Row, c.Col)
		}
		seen[k] = true
		actual := unwrap(rows[c.Row][c.Col-1])
		if !matches(actual, c.Expected, c.Rule) {
			return fmt.Errorf("N=%s %s col %d expected %s actual %s", c.Row, names[c.Col], c.Col, c.Expected, actual)
		}
	}
	return nil
}
