package cli

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"autoresearcher/internal/intake"
)

type cliRoundTripFunc func(*http.Request) (*http.Response, error)

func (f cliRoundTripFunc) RoundTrip(r *http.Request) (*http.Response, error) {
	return f(r)
}

type cliMockExtractor struct{}

func (cliMockExtractor) ExtractPages(_ context.Context, _ []byte, _ int) (int, []intake.RawPage, error) {
	return 2, []intake.RawPage{
		{PhysicalPage: 1, Text: "Introduction to adaptive robust control."},
		{PhysicalPage: 2, Text: "Theorem 1.1: Strong duality holds for discrete control transfer."},
	}, nil
}

func makeMinimalPDFBytes() []byte {
	return []byte("%PDF-1.4\n1 0 obj\n<< /Type /Catalog >>\nendobj\n%%EOF\n")
}

func TestResearchIntakeUsageRegistration(t *testing.T) {
	if !strings.Contains(UsageText(), "research-intake") {
		t.Fatal("UsageText() must list research-intake subcommand")
	}
}

func TestResearchIntakeCredentialsEnvAfterScrubEnvAndExitCodes(t *testing.T) {
	prevHook := researchIntakeExtractorHook
	researchIntakeExtractorHook = cliMockExtractor{}
	t.Cleanup(func() { researchIntakeExtractorHook = prevHook })

	// Capture and restore full process environment because ScrubEnv() calls os.Clearenv().
	origEnv := os.Environ()
	t.Cleanup(func() {
		os.Clearenv()
		for _, kv := range origEnv {
			if k, v, ok := strings.Cut(kv, "="); ok {
				_ = os.Setenv(k, v)
			}
		}
	})

	// Set an ambient OPENALEX_API_KEY, then scrub the environment like Main() does.
	_ = os.Setenv("OPENALEX_API_KEY", "ambient-should-be-scrubbed-123456")
	if err := ScrubEnv(); err != nil {
		t.Fatalf("ScrubEnv: %v", err)
	}
	if _, exists := os.LookupEnv("OPENALEX_API_KEY"); exists {
		t.Fatal("ScrubEnv failed to remove ambient OPENALEX_API_KEY")
	}

	const keySecret = "fixture-cli-openalex-key-887766"
	credsPath := filepath.Join(t.TempDir(), "credentials.env")
	if err := os.WriteFile(credsPath, []byte("OPENALEX_API_KEY="+keySecret+"\n"), 0600); err != nil {
		t.Fatal(err)
	}

	var mu sync.Mutex
	var openAlexQueries []string
	var sawKey bool
	const privateTopic = "PRIVATE_TOPIC_NEVER_REMOTE_7711"

	tr := cliRoundTripFunc(func(r *http.Request) (*http.Response, error) {
		if strings.Contains(r.URL.String(), privateTopic) {
			t.Errorf("private --topic leaked in remote request URL: %s", r.URL.String())
		}
		switch r.URL.Host {
		case "api.openalex.org":
			mu.Lock()
			openAlexQueries = append(openAlexQueries, r.URL.Query().Get("search"))
			if r.URL.Query().Get("api_key") == keySecret {
				sawKey = true
			}
			mu.Unlock()
			return &http.Response{
				StatusCode: http.StatusOK,
				Header:     http.Header{"Content-Type": []string{"application/json"}},
				Body: io.NopCloser(strings.NewReader(`{
  "results": [
    {
      "id": "https://openalex.org/W42",
      "doi": "https://doi.org/10.1137/24m999001",
      "title": "Adaptive Robust Control Transfer",
      "publication_year": 2024,
      "best_oa_location": {"pdf_url": "https://arxiv.org/pdf/2403.11111.pdf"}
    }
  ]
}`)),
			}, nil
		case "arxiv.org":
			return &http.Response{
				StatusCode: http.StatusOK,
				Header:     http.Header{"Content-Type": []string{"application/pdf"}},
				Body:       io.NopCloser(bytes.NewReader(makeMinimalPDFBytes())),
			}, nil
		case "api.zbmath.org":
			return &http.Response{
				StatusCode: http.StatusNotFound,
				Header:     http.Header{"Content-Type": []string{"application/json"}},
				Body:       io.NopCloser(strings.NewReader(`{"status":{"status_code":404,"internal_code":"successful access. No results found."},"result":null}`)),
			}, nil
		case "export.arxiv.org":
			return &http.Response{
				StatusCode: http.StatusOK,
				Header:     http.Header{"Content-Type": []string{"application/atom+xml"}},
				Body:       io.NopCloser(strings.NewReader(`<?xml version="1.0"?><feed></feed>`)),
			}, nil
		default:
			return &http.Response{
				StatusCode: http.StatusOK,
				Header:     http.Header{"Content-Type": []string{"application/json"}},
				Body:       io.NopCloser(strings.NewReader(`{"results":[],"message":{"items":[]},"notes":[],"response":{"docs":[]}}`)),
			}, nil
		}
	})

	// Exit 0: success with repeatable --query, --credentials-env, and --json.
	runDir := filepath.Join(t.TempDir(), "run-ok")
	var stdout, stderr bytes.Buffer
	code, err := RunResult(context.Background(), []string{
		"research-intake",
		"--topic", privateTopic,
		"--query", "adaptive robust optimization",
		"--query", "discrete optimal control",
		"--run-dir", runDir,
		"--credentials-env", credsPath,
		"--json",
	}, &stdout, &stderr, tr)
	if code != 0 || err != nil {
		t.Fatalf("expected exit 0, got code=%d err=%v stderr=%s", code, err, stderr.String())
	}
	if !sawKey {
		t.Fatal("expected --credentials-env OpenAlex key to be sent after ScrubEnv()")
	}
	if len(openAlexQueries) != 2 || openAlexQueries[0] != "adaptive robust optimization" || openAlexQueries[1] != "discrete optimal control" {
		t.Fatalf("expected independent repeatable queries, got %v", openAlexQueries)
	}
	if strings.Contains(stdout.String(), keySecret) || strings.Contains(stderr.String(), keySecret) {
		t.Fatal("credential secret leaked into CLI stdout/stderr")
	}
	var dossier intake.Dossier
	if err := json.Unmarshal(stdout.Bytes(), &dossier); err != nil {
		t.Fatalf("expected valid JSON dossier on stdout: %v", err)
	}
	if dossier.SchemaVersion != intake.DossierSchemaVersion || len(dossier.IngestedSources) != 1 {
		t.Fatalf("unexpected dossier: %+v", dossier)
	}

	// Exit 2: whitespace-only --topic, whitespace-only --query, invalid --credentials-env, unknown flag.
	badCreds := filepath.Join(t.TempDir(), "world_readable.env")
	if err := os.WriteFile(badCreds, []byte("OPENALEX_API_KEY="+keySecret+"\n"), 0644); err != nil {
		t.Fatal(err)
	}
	exit2Cases := []struct {
		name string
		args []string
	}{
		{"unknown-flag", []string{"research-intake", "--nope", "1"}},
		{"whitespace-topic", []string{"research-intake", "--topic", "   \t ", "--query", "control", "--run-dir", t.TempDir()}},
		{"whitespace-query", []string{"research-intake", "--topic", "control", "--query", "  ", "--run-dir", t.TempDir()}},
		{"bad-max-pdfs", []string{"research-intake", "--topic", "control", "--query", "control", "--max-pdfs", "25", "--run-dir", t.TempDir()}},
		{"bad-creds-mode", []string{"research-intake", "--topic", "control", "--query", "control", "--credentials-env", badCreds, "--run-dir", t.TempDir()}},
		{"dnd-hit", []string{"research-intake", "--topic", "WOWII conjecture 402", "--query", "graph", "--run-dir", t.TempDir()}},
	}
	for _, tc := range exit2Cases {
		t.Run(tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			got, _ := RunResult(context.Background(), tc.args, &out, &errBuf, tr)
			if got != 2 {
				t.Fatalf("%s: expected exit 2, got %d (stderr=%s)", tc.name, got, errBuf.String())
			}
		})
	}

	// Exit 2: immutability guard when 01_intake/problem.json exists.
	immDir := t.TempDir()
	if err := os.Mkdir(filepath.Join(immDir, "01_intake"), 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(immDir, "01_intake", "problem.json"), []byte("{}"), 0600); err != nil {
		t.Fatal(err)
	}
	code, _ = RunResult(context.Background(), []string{
		"research-intake", "--topic", "control", "--query", "control", "--run-dir", immDir,
	}, &bytes.Buffer{}, &bytes.Buffer{}, tr)
	if code != 2 {
		t.Fatalf("expected exit 2 for immutable run-dir, got %d", code)
	}

	// Exit 1: operational failure when DND registry cannot be located.
	emptyRepoRoot := t.TempDir()
	code, _ = RunResult(context.Background(), []string{
		"research-intake", "--topic", "control", "--query", "control", "--run-dir", t.TempDir(), "--repo-root", emptyRepoRoot,
	}, &bytes.Buffer{}, &bytes.Buffer{}, tr)
	if code != 1 {
		t.Fatalf("expected exit 1 for unreadable DND registry, got %d", code)
	}

	// Exit 1: operational failure when zero sources are ingested.
	failTr := cliRoundTripFunc(func(r *http.Request) (*http.Response, error) {
		return nil, fmt.Errorf("upstream unreachable")
	})
	code, _ = RunResult(context.Background(), []string{
		"research-intake", "--topic", "control", "--query", "control", "--run-dir", t.TempDir(),
	}, &bytes.Buffer{}, &bytes.Buffer{}, failTr)
	if code != 1 {
		t.Fatalf("expected exit 1 for zero ingested sources, got %d", code)
	}
}
