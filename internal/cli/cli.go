// Package cli implements the unified Autoresearcher command-line interface
// shared by cmd/autoresearcher and the deprecated cmd/ar-v6 compatibility shim.
package cli

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/signal"
	"syscall"

	"autoresearcher/internal/version"
)

// AllowedEnvKeys defines the exact environment allowlist preserved by ScrubEnv.
// AR_V6_PYTHON is deliberately excluded so subprocess Python interpreters cannot
// be hijacked via the environment.
var AllowedEnvKeys = []string{
	"PATH",
	"HOME",
	"LANG",
	"LC_ALL",
	"ELAN_HOME",
	"LEAN_NUM_THREADS",
	"AR_PRIVATE_HYGIENE_HASHES",
}

// ScrubEnv strips all environment variables outside AllowedEnvKeys.
func ScrubEnv() error {
	kept := make(map[string]string, len(AllowedEnvKeys))
	for _, k := range AllowedEnvKeys {
		if v, ok := os.LookupEnv(k); ok {
			kept[k] = v
		}
	}
	os.Clearenv()
	for _, k := range AllowedEnvKeys {
		if v, ok := kept[k]; ok {
			if err := os.Setenv(k, v); err != nil {
				return err
			}
		}
	}
	return nil
}

// UsageText returns the unified CLI usage summary.
func UsageText() string {
	return fmt.Sprintf(`autoresearcher %s

Subcommands:
  version        Print release version and VCS revision
  research-intake Bind PDF research to 01_intake/problem.json or scaffold drafts with --topic
  novelty-check  Screen a candidate claim against DND and literature registries
  novelty-doctor Validate registry credentials and probe literature sources
  falsify-run    Replay trusted controls and sign a live exact falsification run
  admit          Evaluate intake, novelty and signed falsification for proof admission
  trust-init     Provision external signing keys, policy and Herdr review runners
  proof-run      Launch a live admitted proof with active wall, wave and stall limits
  proof-import   Authenticate and reverify a proof for a fresh admitted run
  proof-simplify Polish an authoritative verified proof once before drafting
  sublemma-falsify Screen a Lean sublemma in the offline solver sandbox
  loogle-local   Build or query the pinned offline Mathlib type index
  mathlib-semantic Provision, build or query the signed offline semantic Mathlib index
  midproof-lookup Retrieve bounded references during an active Strategist turn
  paper-run      Draft, check and sequentially referee a verified proof (internal only)
  paper-override-sign Sign one eligible owner exception for a pending paper decision
  proof-profile  Inspect the verified Lean declaration and tactic inventory
  bib-verify     Check manuscript citations and bibliography against live registries
  pdf-lint       Compile and inspect manuscript layout in an isolated workspace
  export-docx    Export an approved sealed manuscript to an external Word document
  pipeline-check Check research handoffs through stage 1..7 (live or read-only archival)
  verify         Zero-drift Mathlib 4 Lean verifier (Challenge.lean + Solution/ + leanchecker)
  repair         APOLLO cheap-first tactic repair cascade
  compress       grh-lean 3-stage proof compression with zero-drift re-verification
  track          Do-Not-Duplicate gate (check-dup) & track catalogs (list)
  telemetry      SQLite + JSONL telemetry logging (log) & efficiency reports (report)
  stats          Summarize candidate ledger metrics (Markdown, JSON, HTML, SVG)
  table-check    Verify LaTeX tables against registered producers or metrics JSON
  explore        Generate local interactive proof explorer HTML
  publish        Generate Interactive Proof Explorer + vector figures + paper.pdf
  loop           Bounded or infinite multi-track discovery loop with stop-file support

Proof and discovery compute require --clearance-policy, --clearance, --prover-family,
and a track profile (--domain for track0).
`, version.BaseVersion())
}

// Main scrubs the process environment, optionally prints a 1-line deprecation
// notice to stderr, dispatches the CLI, and terminates the process.
func Main(args []string, deprecationNotice string) {
	if err := ScrubEnv(); err != nil {
		fmt.Fprintf(os.Stderr, "environment scrub failed: %v\n", err)
		os.Exit(2)
	}
	if deprecationNotice != "" {
		fmt.Fprintln(os.Stderr, deprecationNotice)
	}
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	code := Run(ctx, args, os.Stdout, os.Stderr)
	stop()
	os.Exit(code)
}

type runConfig struct {
	stdout      io.Writer
	stderr      io.Writer
	transport   http.RoundTripper
	pythonBin   string
	verifierBin string
	repoRoot    string
}

type commandHandler func(context.Context, []string, runConfig) (int, error)

var subcommands = map[string]commandHandler{
	"version":             func(_ context.Context, args []string, cfg runConfig) (int, error) { return cmdVersion(args, cfg) },
	"research-intake":     cmdResearchIntake,
	"novelty-check":       cmdNoveltyCheck,
	"novelty-doctor":      cmdNoveltyDoctor,
	"falsify-run":         cmdFalsifyRun,
	"admit":               cmdAdmit,
	"trust-init":          cmdTrustInit,
	"proof-run":           cmdProofRun,
	"proof-import":        cmdProofImport,
	"proof-simplify":      cmdProofSimplify,
	"sublemma-falsify":    cmdSublemmaFalsify,
	"loogle-local":        cmdLoogleLocal,
	"mathlib-semantic":    cmdMathlibSemantic,
	"midproof-lookup":     cmdMidproofLookup,
	"paper-run":           cmdPaperRun,
	"paper-override-sign": cmdPaperOverrideSign,
	"proof-profile":       paperDiagnostic("proof-profile"),
	"bib-verify":          paperDiagnostic("bib-verify"),
	"pdf-lint":            paperDiagnostic("pdf-lint"),
	"export-docx":         cmdExportDocx,
	"pipeline-check":      cmdPipelineCheck,
	"verify":              cmdVerify,
	"repair":              cmdRepair,
	"compress":            cmdCompress,
	"track":               func(_ context.Context, args []string, cfg runConfig) (int, error) { return cmdTrack(args, cfg) },
	"telemetry":           cmdTelemetry,
	"stats":               func(_ context.Context, args []string, cfg runConfig) (int, error) { return cmdStats(args, cfg) },
	"table-check":         func(_ context.Context, args []string, cfg runConfig) (int, error) { return cmdTableCheck(args, cfg) },
	"explore":             func(_ context.Context, args []string, cfg runConfig) (int, error) { return cmdExplore(args, cfg) },
	"publish":             cmdPublish,
	"loop":                cmdLoop,
}

// Run executes the unified CLI and writes any operational errors to stderr.
func Run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	code, err := runWithConfig(ctx, args, runConfig{stdout: stdout, stderr: stderr})
	if err != nil {
		fmt.Fprintln(stderr, err)
		if code == 0 {
			code = 1
		}
	}
	return code
}

// RunResult executes the unified CLI with an optional custom HTTP transport
// (primarily for offline/mocked tests) and returns both exit code and error.
func RunResult(ctx context.Context, args []string, stdout, stderr io.Writer, transport http.RoundTripper) (int, error) {
	return runWithConfig(ctx, args, runConfig{stdout: stdout, stderr: stderr, transport: transport})
}

func isHelpFlag(arg string) bool {
	return arg == "-h" || arg == "--help" || arg == "help"
}

func isVersionFlag(arg string) bool {
	return arg == "--version" || arg == "-version"
}

func runWithConfig(ctx context.Context, args []string, cfg runConfig) (int, error) {
	if cfg.stdout == nil {
		cfg.stdout = io.Discard
	}
	if cfg.stderr == nil {
		cfg.stderr = io.Discard
	}
	if len(args) == 0 || isHelpFlag(args[0]) {
		fmt.Fprint(cfg.stdout, UsageText())
		return 0, nil
	}
	if isVersionFlag(args[0]) {
		return cmdVersion(nil, cfg)
	}
	handler, ok := subcommands[args[0]]
	if !ok {
		return 2, fmt.Errorf("unknown subcommand %q\n%s", args[0], UsageText())
	}
	return handler(ctx, args[1:], cfg)
}

func printJSON(out io.Writer, v any) error {
	enc := json.NewEncoder(out)
	enc.SetIndent("", "  ")
	return enc.Encode(v)
}

func writeJSONLine(out io.Writer, v any) error {
	return json.NewEncoder(out).Encode(v)
}

func rejectVerifierBinOverride(string) error {
	return errors.New("--verifier-bin override is forbidden; verifier is locked to current executable")
}
