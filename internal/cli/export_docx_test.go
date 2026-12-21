package cli

import (
	"bytes"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"autoresearcher/internal/exportdocx"
)

func TestExportDocxCLIOptions(t *testing.T) {
	home := t.TempDir()
	t.Setenv("HOME", home)
	var o exportDocxFlags
	args := []string{"--run-dir", "sealed", "--out", "paper.docx"}
	if err := o.parse(args, io.Discard); err != nil {
		t.Fatal(err)
	}
	if o.PolicyPath != filepath.Join(home, ".local/state/autoresearcher/trust/clearance-policy.json") || o.PandocBin != "/usr/bin/pandoc" || o.PandocSHA256 != "" || o.json {
		t.Fatal("incorrect trust or executable defaults")
	}
	pin := exportdocx.ApprovedPandocSHA256s[0]
	args = append(args, "--clearance-policy", "policy", "--archive-manifest", "archive", "--reference-docx", "template.docx", "--pandoc-bin", "pandoc", "--pandoc-sha256", pin, "--json")
	if err := o.parse(args, io.Discard); err != nil {
		t.Fatal(err)
	}
	if !o.json || o.RunDir != "sealed" || o.Out != "paper.docx" || o.ReferenceDocx != "template.docx" || o.PolicyPath != "policy" || o.ArchiveManifest != "archive" || o.PandocBin != "pandoc" || o.PandocSHA256 != pin {
		t.Fatal("ignored export options")
	}
}

func TestExportDocxDispatchAndFailures(t *testing.T) {
	var help bytes.Buffer
	Run(t.Context(), []string{"export-docx", "--help"}, &help, &help)
	if !strings.Contains(UsageText(), "  export-docx ") || !strings.Contains(help.String(), "Usage of export-docx:") {
		t.Fatal("missing export-docx dispatch or usage")
	}
	for _, name := range strings.Fields("run-dir out clearance-policy archive-manifest reference-docx pandoc-bin pandoc-sha256 json") {
		if !strings.Contains(help.String(), "-"+name) {
			t.Errorf("missing flag %s", name)
		}
	}
	run := t.TempDir()
	dest := filepath.Join(t.TempDir(), "artifact.docx")
	base := []string{"export-docx", "--run-dir", run, "--out", dest, "--json"}
	for _, args := range [][]string{
		{"export-docx"}, {"export-docx", "--run-dir", run}, {"export-docx", "--out", dest},
		append(base, "unexpected"), append(base, "--legacy-attestation", "legacy"), append(base, "--pandoc-sha256="),
		append(base, "--pandoc-sha256", "ab"), append(base, "--pandoc-sha256", strings.Repeat("z", 64)),
		append(base, "--pandoc-bin", "--json"), append(base, "--unknown"), base,
	} {
		var stdout, stderr bytes.Buffer
		if code := Run(t.Context(), args, &stdout, &stderr); code != 2 || stdout.Len() != 0 || stderr.Len() == 0 {
			t.Fatalf("%v: code %d, stdout %q, stderr %q", args, code, stdout.String(), stderr.String())
		}
		if _, err := os.Lstat(dest); !os.IsNotExist(err) {
			t.Fatal("published a document from invalid flags or an unsealed run")
		}
	}
}
