package cli

import (
	"bytes"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"autoresearcher/internal/admission"
	"autoresearcher/internal/admission/testdata/runfixture"
	"autoresearcher/internal/intake/evidence"
	"autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
)

func TestResearchIntakeProblemCLI(t *testing.T) {
	run := t.TempDir()
	problem := filepath.Join(run, admission.ProblemPath)
	if err := os.Mkdir(filepath.Dir(problem), 0700); err != nil {
		t.Fatal(err)
	}
	fixture := runfixture.New(t)
	testkeys.Write(t, problem, fixture.P)
	pdf := filepath.Join(t.TempDir(), "private.pdf")
	if err := os.WriteFile(pdf, makeMinimalPDFBytes(), 0600); err != nil {
		t.Fatal(err)
	}
	prev := researchIntakeExtractorHook
	researchIntakeExtractorHook = cliMockExtractor{}
	t.Cleanup(func() { researchIntakeExtractorHook = prev })
	never := cliRoundTripFunc(func(*http.Request) (*http.Response, error) {
		t.Fatal("unexpected egress")
		return nil, nil
	})
	for _, flags := range [][]string{
		{"--live", "--offline"}, {"--topic", "draft"}, {"--write-starter"}, {"--query", "unapproved"},
		{"--credentials-env", "invalid"}, {"--live", "--credentials-env", problem}, {"--max-pdfs", "0"},
	} {
		args := append([]string{"research-intake", "--problem", problem, "--local-pdf", pdf}, flags...)
		if code, err := RunResult(t.Context(), args, &bytes.Buffer{}, &bytes.Buffer{}, never); code != 2 || err == nil {
			t.Fatalf("flags %v: %d %v", flags, code, err)
		}
	}
	var stdout, stderr bytes.Buffer
	args := []string{"research-intake", "--problem", problem, "--local-pdf", pdf, "--json"}
	code, err := RunResult(t.Context(), args, &stdout, &stderr, never)
	var m evidence.Manifest
	if code != 0 || err != nil || stderr.Len() != 0 || novelty.Decode(stdout.Bytes(), &m) != nil || len(m.Sources) != 1 {
		t.Fatal(code, err, stderr.String())
	}
	if m.Sources[0].SourcePDFSHA256 != runfixture.Hash(makeMinimalPDFBytes()) || strings.Contains(stdout.String(), pdf) {
		t.Fatal("wrong content digest or pathname disclosure")
	}
	stdout.Reset()
	if code, err := RunResult(t.Context(), args[:len(args)-1], &stdout, &stderr, never); code != 0 || err != nil || !strings.Contains(stdout.String(), m.SourceExtractsSHA256) {
		t.Fatal(code, err, stdout.String())
	}
}
