package paper

import (
	"errors"
	"fmt"
	"regexp"
	"strings"
	"unicode"
	"unicode/utf8"
)

const (
	FullProof          = "full_proof"
	SketchPlusAppendix = "sketch_plus_appendix"
	ShortBlueprint     = "short_blueprint"
)

var sha256Pattern = regexp.MustCompile(`^[0-9a-f]{64}$`)

// graphicLength counts non-space runes in a single-line signed field.
// Reject invalid UTF-8 and non-graphic characters, including Cc and Cf.
func graphicLength(s string) int {
	if !utf8.ValidString(s) {
		return -1
	}
	n := 0
	for _, r := range s {
		if !unicode.IsGraphic(r) {
			return -1
		}
		if !unicode.IsSpace(r) {
			n++
		}
	}
	return n
}

func validLabel(s string) bool {
	return strings.TrimSpace(s) == s && graphicLength(s) > 0
}

// ModeRank returns -1 for an unknown mode; it is never a valid downgrade.
func ModeRank(mode string) int {
	switch mode {
	case FullProof:
		return 2
	case SketchPlusAppendix:
		return 1
	case ShortBlueprint:
		return 0
	default:
		return -1
	}
}

func ValidateDowngrade(current, target string, downgradeCount int) error {
	if downgradeCount != 0 {
		return errors.New("invalid or exhausted editor veto budget")
	}
	if ModeRank(target) < 0 || ModeRank(target) >= ModeRank(current) {
		return fmt.Errorf("not a strict mode downgrade: %q -> %q", current, target)
	}
	return nil
}

// ValidateModeDecision checks the payload. The caller must also authenticate
// the router (or sweep transition) and compare the digests to frozen files.
func ValidateModeDecision(d ModeDecision) error {
	if d.SchemaVersion != ModeDecisionSchema || !sha256Pattern.MatchString(d.ProofProfileSHA256) || ModeRank(d.Mode) < 0 {
		return errors.New("invalid mode decision schema, proof binding or mode")
	}
	if _, err := LookupVenueProfile(d.VenueProfile); err != nil {
		return err
	}
	switch d.Family {
	case "google", "openai", "anthropic", "deepseek":
	default:
		return errors.New("unknown router family")
	}
	if strings.TrimSpace(d.Rationale) == "" || !validLabel(d.Model) || strings.Contains(strings.ToLower(d.Model), "gemini-helium") || !validLabel(d.SessionID) {
		return errors.New("invalid router rationale, model or session")
	}
	if d.DowngradeCount == 0 {
		if d.PreviousMode != "" || d.PriorModeDecisionSHA256 != "" || d.C3ReviewSHA256 != "" {
			return errors.New("unexpected initial downgrade history")
		}
	} else {
		if !sha256Pattern.MatchString(d.C3ReviewSHA256) || !sha256Pattern.MatchString(d.PriorModeDecisionSHA256) {
			return errors.New("missing editor or prior decision binding")
		}
		if err := ValidateDowngrade(d.PreviousMode, d.Mode, d.DowngradeCount-1); err != nil {
			return err
		}
	}
	return validateAllocation(d.Mode, d.ProofAllocation)
}

func validateAllocation(mode string, a ProofAllocation) error {
	seen := map[string]bool{}
	for _, group := range [][]string{a.MainText, a.Appendix, a.Blueprint} {
		for _, decl := range group {
			if !validLabel(decl) || seen[decl] {
				return fmt.Errorf("invalid or repeated proof allocation %q", decl)
			}
			seen[decl] = true
		}
	}
	if len(seen) == 0 || (mode == FullProof && len(a.MainText) != len(seen)) ||
		(mode == SketchPlusAppendix && (len(a.Appendix) == 0 || len(a.Blueprint) != 0)) ||
		(mode == ShortBlueprint && (len(a.Blueprint) == 0 || len(a.Appendix) != 0)) {
		return errors.New("proof allocation inconsistent with mode")
	}
	return nil
}
