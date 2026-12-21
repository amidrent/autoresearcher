package cli

import (
	"context"
	"encoding/hex"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"autoresearcher/internal/exportdocx"
)

type exportDocxFlags struct {
	exportdocx.ExportOptions
	json bool
}

func (o *exportDocxFlags) parse(args []string, stderr io.Writer) error {
	fs := flag.NewFlagSet("export-docx", flag.ContinueOnError)
	fs.SetOutput(stderr)
	fs.StringVar(&o.RunDir, "run-dir", "", "sealed research run (read-only)")
	fs.StringVar(&o.Out, "out", "", "external output .docx")
	fs.StringVar(&o.ReferenceDocx, "reference-docx", "", "external Word style template")
	fs.StringVar(&o.PolicyPath, "clearance-policy", "", "external trust policy (default: user trust root)")
	fs.StringVar(&o.ArchiveManifest, "archive-manifest", "", "owner-signed manifest for archived runs")
	fs.StringVar(&o.PandocBin, "pandoc-bin", "/usr/bin/pandoc", "approved pandoc executable")
	fs.Func("pandoc-sha256", "narrow the approved pandoc digests to one SHA-256", func(value string) error {
		if _, err := hex.DecodeString(value); len(value) != 64 || err != nil {
			return errors.New("expected 64 hexadecimal digits")
		}
		o.PandocSHA256 = value
		return nil
	})
	fs.BoolVar(&o.json, "json", false, "print the export receipt as JSON")
	if err := validateFlagArgs(fs, args); err != nil {
		return err
	}
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 || o.RunDir == "" || o.Out == "" {
		return errors.New("export-docx requires --run-dir and --out without positional arguments")
	}
	if o.PolicyPath == "" {
		home, err := os.UserHomeDir()
		if err != nil {
			return err
		}
		o.PolicyPath = filepath.Join(home, ".local/state/autoresearcher/trust", policyFile)
	}
	return nil
}

func cmdExportDocx(ctx context.Context, args []string, cfg runConfig) (int, error) {
	var o exportDocxFlags
	if err := o.parse(args, cfg.stderr); err != nil {
		return 2, err
	}
	receipt, err := exportdocx.Export(ctx, o.ExportOptions)
	if err != nil {
		return 2, fmt.Errorf("export-docx: %w", err)
	}
	if o.json {
		err = writeJSONLine(cfg.stdout, receipt)
	} else {
		_, err = fmt.Fprintf(cfg.stdout, "Exported %s (%s, round %d), DOCX SHA-256: %s\n", receipt.RunID, receipt.EffectiveVerdict, receipt.FinalRound, receipt.DocxSHA256)
	}
	if err != nil {
		return 2, err
	}
	return 0, nil
}
