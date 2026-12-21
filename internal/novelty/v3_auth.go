package novelty

import (
	"bytes"
	"crypto/ed25519"
	"encoding/base64"
	"encoding/json/jsontext"
	json "encoding/json/v2"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"syscall"
)

// V3Domain is a closed set. The schema selects the signing principal; neither a
// caller-provided key path nor an unauthenticated envelope selects a public key.
type V3Domain string

const (
	V3Contour0Receipt      V3Domain = "autoresearcher/v3/contour0-receipt/v1\x00"
	V3ModeDecision         V3Domain = "autoresearcher/v3/mode-decision/v1\x00"
	V3PCReview             V3Domain = "autoresearcher/v3/pc-review/v1\x00"
	V3RoundCheckpoint      V3Domain = "autoresearcher/v3/round-checkpoint/v1\x00"
	V3RoundReceipt         V3Domain = "autoresearcher/v3/round-receipt/v1\x00"
	V3PCDecision           V3Domain = "autoresearcher/v3/pc-decision/v1\x00"
	V3OwnerPaperOverride   V3Domain = "autoresearcher/v3/owner-paper-override/v1\x00"
	V4KernelReplay         V3Domain = "autoresearcher/v4/kernel-replay/v1\x00"
	V4ProofMeta            V3Domain = "autoresearcher/v4/proof-meta/v1\x00"
	V4CriticReview         V3Domain = "autoresearcher/v4/critic-review/v1\x00"
	V4RunLedger            V3Domain = "autoresearcher/v4/run-ledger/v1\x00"
	V4LegacyRunAttestation V3Domain = "autoresearcher/v4/legacy-run/v1\x00"
	V4SemanticIndex        V3Domain = "autoresearcher/v4/semantic-index/v1\x00"
)

var errV3Auth = errors.New("invalid v3 signing domain, principal or payload")

type v3Subject struct {
	role    string
	pub     []byte
	message []byte
}

// Keep this layer below internal/paper. The typed caller decodes the full
// closed schema; this projection enforces key/domain separation independently.
func v3Message(p Policy, domain V3Domain, payload any) (v3Subject, error) {
	var bad v3Subject
	raw, err := Canonical(payload)
	var head struct {
		Schema    string `json:"schema_version"`
		Family    string `json:"family"`
		Downgrade *int   `json:"downgrade_count"`
		Rationale string `json:"rationale"`
	}
	if err != nil || json.Unmarshal(raw, &head) != nil {
		return bad, errV3Auth
	}
	role, pub := "sweep", p.SweepPub
	inline := true
	switch domain {
	case V4KernelReplay:
		if head.Schema != "ar.kernel_replay_receipt.v1" {
			return bad, errV3Auth
		}
		inline = false
	case V4ProofMeta:
		if head.Schema != "ar.proof_provenance.v1" && head.Schema != "ar.proof_provenance.v2" {
			return bad, errV3Auth
		}
		inline = false
	case V4CriticReview:
		if head.Schema != "ar.critic_review.v1" {
			return bad, errV3Auth
		}
	case V4RunLedger:
		if head.Schema != "ar.run_ledger.v1" && head.Schema != "ar.import_event.v1" {
			return bad, errV3Auth
		}
	case V4LegacyRunAttestation:
		if head.Schema != "ar.legacy_run_attestation.v1" {
			return bad, errV3Auth
		}
		role, pub, inline = "owner", p.OwnerPub, false
	case V4SemanticIndex:
		if head.Schema != "ar.semantic_index_envelope.v1" {
			return bad, errV3Auth
		}
	case V3Contour0Receipt:
		// Attempts share the C0 authority and domain, but have a distinct
		// mandatory signed schema and cannot be replayed as a sealed receipt.
		if head.Schema != "ar.contour0_receipt.v1" && head.Schema != "ar.contour0_attempt.v1" {
			return bad, errV3Auth
		}
		inline = head.Schema == "ar.contour0_attempt.v1"
	case V3ModeDecision, V3PCReview:
		if !slices.Contains(policyFamilies(p.SchemaVersion), head.Family) || p.RedTeamPubs[head.Family] == nil {
			return bad, errV3Auth
		}
		if domain == V3PCReview {
			if head.Schema != "ar.pc_review.v1" {
				return bad, errV3Auth
			}
		} else {
			if head.Schema != "ar.mode_decision.v1" || head.Downgrade == nil || (*head.Downgrade != 0 && *head.Downgrade != 1) {
				return bad, errV3Auth
			}
			inline = false
			// The router DTO stores the complete Markdown in rationale and
			// the structured output in decision. Bind both byte identities
			// without adding wire fields or requiring a mutable sidecar.
			raw, err = Canonical(map[string]any{"decision": jsontext.Value(raw), "report_sha256": sha([]byte(head.Rationale)), "structured_output_sha256": sha(raw)})
			if err != nil {
				return bad, errV3Auth
			}
		}
		if domain == V3PCReview || *head.Downgrade == 0 {
			role, pub = "redteam-"+head.Family, p.RedTeamPubs[head.Family]
		}
	case V3RoundCheckpoint:
		if head.Schema != "ar.round_checkpoint.v1" {
			return bad, errV3Auth
		}
	case V3RoundReceipt:
		if head.Schema != "ar.round_receipt.v1" {
			return bad, errV3Auth
		}
	case V3PCDecision:
		if head.Schema != "ar.pc_decision.v1" {
			return bad, errV3Auth
		}
	case V3OwnerPaperOverride:
		if head.Schema != "ar.owner_override.v1" {
			return bad, errV3Auth
		}
		role, pub, inline = "owner", p.OwnerPub, false
	default:
		return bad, errV3Auth
	}
	if inline {
		var fields map[string]jsontext.Value
		if json.Unmarshal(raw, &fields) != nil || fields["signature"] == nil {
			return bad, errV3Auth
		}
		delete(fields, "signature")
		raw, err = Canonical(fields)
	}
	if err != nil || len(pub) != ed25519.PublicKeySize {
		return bad, errV3Auth
	}
	return v3Subject{role, pub, append([]byte(domain), raw...)}, nil
}

// SignV3 takes an inner receipt/decision/override for nested envelopes, and
// the entire DTO for inline signatures (the signature member is excluded).
// trustDir is the external trust-init root, not a path supplied by a run.
func SignV3(trustDir string, p Policy, domain V3Domain, payload any) ([]byte, error) {
	subject, err := v3Message(p, domain, payload)
	if err != nil || p.validate() != nil {
		return nil, errV3Auth
	}
	path := filepath.Join(trustDir, "keys", subject.role+".ed25519")
	if !filepath.IsAbs(trustDir) || filepath.Clean(trustDir) != trustDir || !external(path) {
		return nil, errV3Auth
	}
	for _, dir := range []string{trustDir, filepath.Dir(path)} {
		st, err := os.Lstat(dir)
		if err != nil || st.Mode() != os.ModeDir|0700 || st.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
			return nil, errV3Auth
		}
	}
	n := base64.StdEncoding.EncodedLen(ed25519.PrivateKeySize)
	raw, err := readFile(path, int64(n+1), true, true)
	defer clear(raw)
	if err != nil || len(raw) != n+1 || raw[n] != '\n' {
		return nil, errV3Auth
	}
	key := make(ed25519.PrivateKey, base64.StdEncoding.DecodedLen(n))
	defer clear(key)
	size, err := base64.StdEncoding.Strict().Decode(key, raw[:n])
	if err != nil || size != ed25519.PrivateKeySize {
		return nil, errV3Auth
	}
	derived := ed25519.NewKeyFromSeed(key[:ed25519.SeedSize])
	defer clear(derived)
	if !bytes.Equal(key[:size], derived) || !bytes.Equal(derived[ed25519.SeedSize:], subject.pub) {
		return nil, errV3Auth
	}
	return ed25519.Sign(derived, subject.message), nil
}

// VerifyV3 is offline: it uses only the authenticated policy, never a private
// key or any run-provided trust material. LoadPolicy validates key independence.
func VerifyV3(p Policy, domain V3Domain, payload any, signature []byte) bool {
	subject, err := v3Message(p, domain, payload)
	return err == nil && ed25519.Verify(subject.pub, subject.message, signature)
}
