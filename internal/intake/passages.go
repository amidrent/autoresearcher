package intake

import (
	"cmp"
	"context"
	"errors"
	"slices"
	"strings"

	"autoresearcher/internal/intake/evidence"
)

type rankedSource struct {
	source evidence.Source
	score  float64
}

type passage struct {
	quote evidence.Quote
	score float64
}

// Match contiguous text in the same physical page, with whitespace folded
// exactly as in C1. Never glue text across a dropped line, page or redaction.
func (r *research) passages(p RawPage) []passage {
	var best []passage
	var text string
	flush := func() {
		if q := r.metadata(text); q != "" && len(strings.Fields(q)) >= 3 {
			best = r.keepBest(best, p.PhysicalPage, q)
		}
		text = ""
	}
	for line := range strings.SplitSeq(p.Text, "\n") {
		line = strings.TrimSpace(line)
		if !evidence.Safe(line) || r.scrubber.Scrub(line) != line {
			flush()
			continue
		}
		for sentence := range strings.SplitAfterSeq(line, ". ") {
			part := strings.Join(strings.Fields(sentence), " ")
			anchor := evidence.Kind(part) != ""
			if anchor && len(strings.Fields(text)) >= 3 || len(text)+1+len(part) > evidence.MaxQuote {
				flush()
			}
			if text != "" {
				text += " " + part
			} else if anchor {
				text = part
			}
			// Preserve short labels (e.g. "Lemma 3.") with their statement,
			// but never attach unrelated sentences after a complete claim.
			if strings.HasSuffix(text, ".") && len(strings.Fields(text)) >= 3 {
				flush()
			}
		}
	}
	flush()
	return best
}

func (r *research) keepBest(best []passage, page int, text string) []passage {
	q := evidence.Quote{Kind: evidence.Kind(text), PhysicalPage: page, EvidenceQuote: text}
	score := ScorePage(RawPage{PhysicalPage: page, Text: text}, r.tokens)
	for i, old := range best {
		if old.quote.Kind == q.Kind {
			if old.score < score {
				best[i] = passage{q, score}
			}
			return best
		}
	}
	return append(best, passage{q, score})
}

func rankPassages(hits []passage, maxPages int) ([]evidence.Quote, float64) {
	slices.SortStableFunc(hits, func(a, b passage) int { return cmp.Compare(b.score, a.score) })
	var selected, extra []evidence.Quote
	pages, kinds, texts := map[int]bool{}, map[string]bool{}, map[string]bool{}
	for _, h := range hits {
		q := h.quote
		if texts[q.EvidenceQuote] || !pages[q.PhysicalPage] && len(pages) >= maxPages {
			continue
		}
		pages[q.PhysicalPage], texts[q.EvidenceQuote] = true, true
		if kinds[q.Kind] {
			extra = append(extra, q)
		} else {
			selected = append(selected, q)
			kinds[q.Kind] = true
		}
	}
	all := append(selected, extra...)
	if len(all) == 0 {
		return nil, 0
	}
	return all[:min(evidence.MaxQuotes, len(all))], hits[0].score + float64(len(kinds))
}

func (r *research) metadata(value string) string {
	if !evidence.Safe(value) || r.scrubber.Scrub(value) != value || r.creds.ContainsSecret(value) {
		return ""
	}
	return value
}

func (r *research) authors(names []string) []string {
	out := []string{}
	for _, author := range names {
		if safe := r.metadata(author); safe != "" {
			out = append(out, safe)
			if len(out) == evidence.MaxAuthors {
				break
			}
		}
	}
	return out
}

func publicationYear(year int) int {
	if year < evidence.MinYear || year > evidence.MaxYear {
		return 0
	}
	return year
}

// An operator-supplied canonical identity can recover missing PDF metadata.
// Never infer a public identity from a private filename or title similarity.
func (r *research) enrichLocal(hits []Candidate) {
	for _, c := range hits {
		if !c.HasPublicCanonicalID || !r.ids[c.SourceID] {
			continue
		}
		for i := range r.sources {
			s := &r.sources[i].source
			if s.CanonicalID != c.SourceID {
				continue
			}
			if s.Title == "" {
				s.Title = r.metadata(c.Title)
			}
			if len(s.Authors) == 0 {
				s.Authors = r.authors(c.Authors)
			}
			if s.Year == 0 {
				s.Year = publicationYear(c.Year)
			}
		}
	}
}

func (r *research) collect(ctx context.Context, c Candidate, raw []byte, hash string) error {
	if r.hashes[hash] {
		return nil
	}
	var total int
	var pages []RawPage
	var err error
	if r.opts.Extractor == nil {
		total, pages, err = (&PopplerExtractor{}).extractPages(ctx, raw, MaxScanPages, &c)
	} else {
		total, pages, err = r.opts.Extractor.ExtractPages(ctx, raw, MaxScanPages)
	}
	if err != nil {
		return err
	}
	quotes, score, err := r.selectQuotes(ctx, total, pages)
	if err != nil {
		return err
	}
	if len(quotes) == 0 {
		r.report.FailedPDFs++
		return nil
	}
	s := evidence.Source{Registry: c.Registry, PDFURL: c.PDFURL, Title: r.metadata(c.Title), Year: publicationYear(c.Year),
		SourcePDFSHA256: hash, TotalPhysicalPages: total, Quotes: quotes}
	if c.HasPublicCanonicalID && evidence.ValidCanonicalID(c.SourceID) {
		s.CanonicalID = c.SourceID
		r.ids[c.SourceID] = true
	}
	s.Authors = r.authors(c.Authors)
	r.hashes[hash] = true
	r.sources = append(r.sources, rankedSource{s, score})
	return nil
}

func (r *research) selectQuotes(ctx context.Context, total int, pages []RawPage) ([]evidence.Quote, float64, error) {
	var hits []passage
	previous := 0
	for _, page := range pages {
		if err := ctx.Err(); err != nil {
			return nil, 0, err
		}
		if page.PhysicalPage <= previous || page.PhysicalPage > min(MaxScanPages, total) {
			return nil, 0, errors.New("invalid physical page sequence")
		}
		previous = page.PhysicalPage
		hits = append(hits, r.passages(page)...)
	}
	quotes, score := rankPassages(hits, r.opts.MaxPagesPerPDF)
	return quotes, score, nil
}

// Spend bytes on whole records, one ranked quote per paper per pass. Derive
// verified_pages from retained quotations only, never from scanned pages.
func selectSources(ranked []rankedSource, limit int) ([]evidence.Source, error) {
	slices.SortStableFunc(ranked, func(a, b rankedSource) int { return cmp.Compare(b.score, a.score) })
	ranked = ranked[:min(limit, len(ranked))]
	out := make([]evidence.Source, len(ranked))
	remaining := evidence.MaxBytes - evidence.HeaderBytes
	for round := 0; ; round++ {
		added := false
		for i, entry := range ranked {
			if round >= len(entry.source.Quotes) {
				continue
			}
			next, cost := out[i], 0
			if len(next.Quotes) == 0 {
				next = entry.source
				next.Quotes, next.VerifiedPages = nil, nil
			} else {
				cost -= len(next.Block())
			}
			q := entry.source.Quotes[round]
			next.Quotes = append(next.Quotes, q)
			if j, ok := slices.BinarySearch(next.VerifiedPages, q.PhysicalPage); !ok {
				next.VerifiedPages = slices.Insert(slices.Clone(next.VerifiedPages), j, q.PhysicalPage)
			}
			cost += len(next.Block())
			if cost <= remaining {
				out[i], remaining, added = next, remaining-cost, true
			}
		}
		if !added {
			break
		}
	}
	out = slices.DeleteFunc(out, func(s evidence.Source) bool { return len(s.Quotes) == 0 })
	if len(out) == 0 {
		return nil, ErrNoSources
	}
	return out, nil
}
