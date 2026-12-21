package novelty_test

import (
	"crypto/ed25519"
	"encoding/base64"
	"os"
	"path/filepath"
	"slices"
	"testing"

	n "autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
	"autoresearcher/internal/paper"
)

func v3Keys(t *testing.T) (string, *testkeys.Keys) {
	t.Helper()
	dir, keys := t.TempDir(), testkeys.New(t)
	if err := os.Chmod(dir, 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(filepath.Join(dir, "keys"), 0700); err != nil {
		t.Fatal(err)
	}
	for name, key := range keys.Priv {
		if name != "owner" && name != "sweep" {
			name = "redteam-" + name
		}
		if err := os.WriteFile(filepath.Join(dir, "keys", name+".ed25519"), []byte(base64.StdEncoding.EncodeToString(key)+"\n"), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir, keys
}

func TestV3Authorities(t *testing.T) {
	dir, k := v3Keys(t)
	tests := []struct {
		domain     n.V3Domain
		name, role string
		value      any
	}{
		{n.V3Contour0Receipt, "contour0-receipt", "sweep", paper.Contour0Receipt{SchemaVersion: paper.Contour0ReceiptSchema}},
		{n.V3Contour0Receipt, "contour0-receipt", "sweep", paper.Contour0AttemptReceipt{SchemaVersion: paper.Contour0AttemptSchema}},
		{n.V3ModeDecision, "mode-decision", "google", paper.ModeDecision{SchemaVersion: paper.ModeDecisionSchema, Family: "google", Rationale: "Original"}},
		{n.V3ModeDecision, "mode-decision", "sweep", paper.ModeDecision{SchemaVersion: paper.ModeDecisionSchema, Family: "openai", DowngradeCount: 1}},
		{n.V3PCReview, "pc-review", "openai", paper.PCReviewEnvelope{SchemaVersion: paper.PCReviewSchema, Family: "openai"}},
		{n.V3PCReview, "pc-review", "anthropic", paper.PCReviewEnvelope{SchemaVersion: paper.PCReviewSchema, Family: "anthropic"}},
		{n.V3RoundCheckpoint, "round-checkpoint", "sweep", paper.RoundCheckpoint{SchemaVersion: paper.RoundCheckpointSchema}},
		{n.V3RoundReceipt, "round-receipt", "sweep", paper.RoundReceipt{SchemaVersion: paper.RoundReceiptSchema}},
		{n.V3PCDecision, "pc-decision", "sweep", paper.PCDecision{SchemaVersion: paper.PCDecisionSchema}},
		{n.V3OwnerPaperOverride, "owner-paper-override", "owner", paper.OwnerOverride{SchemaVersion: paper.OwnerOverrideSchema}},
	}
	for i, tc := range tests {
		t.Run(tc.name+"/"+tc.role, func(t *testing.T) {
			if string(tc.domain) != "autoresearcher/v3/"+tc.name+"/v1\x00" {
				t.Fatal("wrong domain")
			}
			sig, err := n.SignV3(dir, k.P, tc.domain, tc.value)
			if err != nil || !n.VerifyV3(k.P, tc.domain, tc.value, sig) {
				t.Fatal("round trip", err)
			}
			for j, other := range tests {
				if j != i && (n.VerifyV3(k.P, other.domain, other.value, sig) || tc.domain != other.domain && n.VerifyV3(k.P, other.domain, tc.value, sig)) {
					t.Fatal("cross-domain replay", j)
				}
			}
			wrong := k.P
			wrong.RedTeamPubs = map[string][]byte{}
			for key, v := range k.P.RedTeamPubs {
				wrong.RedTeamPubs[key] = v
			}
			switch tc.role {
			case "sweep":
				wrong.SweepPub = k.P.OwnerPub
			case "owner":
				wrong.OwnerPub = k.P.SweepPub
			default:
				wrong.RedTeamPubs[tc.role] = k.P.SweepPub
			}
			if n.VerifyV3(wrong, tc.domain, tc.value, sig) {
				t.Fatal("wrong principal")
			}
			sig[0] ^= 1
			if n.VerifyV3(k.P, tc.domain, tc.value, sig) {
				t.Fatal("forgery")
			}
		})
	}
	for _, f := range []string{"", "owner", "sweep", "../google", "unknown"} {
		if _, err := n.SignV3(dir, k.P, n.V3PCReview, paper.PCReviewEnvelope{SchemaVersion: paper.PCReviewSchema, Family: f}); err == nil {
			t.Fatal("invalid family", f)
		}
	}
	if _, err := n.SignV3(dir, k.P, n.V3Domain("mistyped"), tests[0].value); err == nil {
		t.Fatal("unknown domain accepted")
	}
}

func TestDeepSeekSigningDomains(t *testing.T) {
	dir, k := v3Keys(t)
	v2 := k.P
	enrollDeepSeek(t, k)
	key := base64.StdEncoding.EncodeToString(k.Priv["deepseek"])
	if err := os.WriteFile(filepath.Join(dir, "keys", "redteam-deepseek.ed25519"), []byte(key+"\n"), 0600); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		domain n.V3Domain
		role   string
		value  any
	}{
		{n.V3ModeDecision, "deepseek", paper.ModeDecision{SchemaVersion: paper.ModeDecisionSchema, Family: "deepseek"}},
		{n.V3ModeDecision, "sweep", paper.ModeDecision{SchemaVersion: paper.ModeDecisionSchema, Family: "deepseek", DowngradeCount: 1}},
		{n.V3PCReview, "deepseek", paper.PCReviewEnvelope{SchemaVersion: paper.PCReviewSchema, Family: "deepseek"}},
	} {
		sig, err := n.SignV3(dir, k.P, tc.domain, tc.value)
		if err != nil || !n.VerifyV3(k.P, tc.domain, tc.value, sig) || n.VerifyV3(v2, tc.domain, tc.value, sig) {
			t.Fatal("wrong policy version for DeepSeek authority", tc.role, err)
		}
		wrong := k.P
		if tc.role == "sweep" {
			wrong.SweepPub = k.P.RedTeamPubs["deepseek"]
		} else {
			wrong.RedTeamPubs = map[string][]byte{"deepseek": k.P.SweepPub}
		}
		if n.VerifyV3(wrong, tc.domain, tc.value, sig) {
			t.Fatal("wrong signing principal", tc.role)
		}
	}
}

func TestV4Authorities(t *testing.T) {
	dir, k := v3Keys(t)
	if len(k.Priv) != 5 {
		t.Fatal("unexpected trust inventory")
	}
	for _, tc := range []struct {
		domain             n.V3Domain
		name, schema, role string
	}{
		{n.V4KernelReplay, "kernel-replay", "ar.kernel_replay_receipt.v1", "sweep"},
		{n.V4ProofMeta, "proof-meta", "ar.proof_provenance.v1", "sweep"},
		{n.V4ProofMeta, "proof-meta", "ar.proof_provenance.v2", "sweep"},
		{n.V4CriticReview, "critic-review", "ar.critic_review.v1", "sweep"},
		{n.V4RunLedger, "run-ledger", "ar.run_ledger.v1", "sweep"},
		{n.V4RunLedger, "run-ledger", "ar.import_event.v1", "sweep"},
		{n.V4LegacyRunAttestation, "legacy-run", "ar.legacy_run_attestation.v1", "owner"},
	} {
		t.Run(tc.schema, func(t *testing.T) {
			payload := map[string]any{"schema_version": tc.schema, "run_id": "control"}
			want := testkeys.SignDomain(k.Priv[tc.role], "autoresearcher/v4/"+tc.name+"/v1\x00", payload)
			if tc.domain == n.V4RunLedger || tc.domain == n.V4CriticReview {
				payload["signature"] = []byte{}
			}
			sig, err := n.SignV3(dir, k.P, tc.domain, payload)
			if err != nil || !slices.Equal(sig, want) || !n.VerifyV3(k.P, tc.domain, payload, sig) {
				t.Fatal("incorrect v4 authority or domain", err)
			}
			for _, other := range []n.V3Domain{n.V3OwnerPaperOverride, n.V4LegacyRunAttestation, n.V4ProofMeta, n.V4CriticReview, n.V4RunLedger, n.V4KernelReplay} {
				if tc.domain != other {
					if _, err := n.SignV3(dir, k.P, other, payload); err == nil || n.VerifyV3(k.P, other, payload, sig) {
						t.Fatal("schema replay", other)
					}
				}
			}
			payload["run_id"] = "other"
			if n.VerifyV3(k.P, tc.domain, payload, sig) {
				t.Fatal("mutation accepted")
			}
		})
	}
}

func TestV3KeyBoundaries(t *testing.T) {
	for _, bad := range []string{"directory", "mode", "hardlink", "symlink", "missing-newline", "extra-newline", "tampered-key", "wrong-key", "wrong-name"} {
		t.Run(bad, func(t *testing.T) {
			dir, k := v3Keys(t)
			name := filepath.Join(dir, "keys", "redteam-google.ed25519")
			check := func(err error) {
				t.Helper()
				if err != nil {
					t.Fatal(err)
				}
			}
			key := ed25519.PrivateKey(k.Priv["google"])
			raw := base64.StdEncoding.EncodeToString(key)
			switch bad {
			case "directory":
				check(os.Chmod(filepath.Dir(name), 0755))
			case "mode":
				check(os.Chmod(name, 0644))
			case "hardlink":
				check(os.Link(name, name+".alias"))
			case "symlink":
				check(os.Rename(name, name+".orig"))
				check(os.Symlink(name+".orig", name))
			case "missing-newline":
				check(os.WriteFile(name, []byte(raw), 0600))
			case "extra-newline":
				check(os.WriteFile(name, []byte(raw+"\n\n"), 0600))
			case "tampered-key":
				key[0] ^= 1
				check(os.WriteFile(name, []byte(base64.StdEncoding.EncodeToString(key)+"\n"), 0600))
			case "wrong-key":
				check(os.WriteFile(name, []byte(base64.StdEncoding.EncodeToString(k.Priv["owner"])+"\n"), 0600))
			case "wrong-name":
				check(os.Rename(name, name+".key"))
			}
			if _, err := n.SignV3(dir, k.P, n.V3PCReview, paper.PCReviewEnvelope{SchemaVersion: paper.PCReviewSchema, Family: "google"}); err == nil {
				t.Fatal("accepted unsafe key")
			}
		})
	}
}

func TestV4SemanticIndexDomain(t *testing.T) {
	dir, k := v3Keys(t)
	payload := map[string]any{
		"schema_version": "ar.semantic_index_envelope.v1",
		"receipt":        map[string]any{"manifest_sha256": "a", "sqlite_sha256": "b"},
	}
	want := testkeys.SignDomain(k.Priv["sweep"], "autoresearcher/v4/semantic-index/v1\x00", payload)
	payload["signature"] = []byte{}
	sig, err := n.SignV3(dir, k.P, n.V4SemanticIndex, payload)
	if err != nil || !slices.Equal(sig, want) || !n.VerifyV3(k.P, n.V4SemanticIndex, payload, sig) {
		t.Fatal("incorrect semantic index authority or domain", err)
	}
	if string(n.V4SemanticIndex) != "autoresearcher/v4/semantic-index/v1\x00" {
		t.Fatal("wrong semantic index domain")
	}
	for _, other := range []n.V3Domain{n.V3OwnerPaperOverride, n.V4ProofMeta, n.V4RunLedger, n.V4LegacyRunAttestation, n.V3PCReview} {
		if n.VerifyV3(k.P, other, payload, sig) {
			t.Fatal("cross-domain replay", other)
		}
	}
	payload["signature"] = sig
	sig2, err := n.SignV3(dir, k.P, n.V4SemanticIndex, payload)
	if err != nil || !slices.Equal(sig, sig2) {
		t.Fatal("inline signature exclusion mismatch", err)
	}
	wrong := k.P
	wrong.SweepPub = k.P.OwnerPub
	if n.VerifyV3(wrong, n.V4SemanticIndex, payload, sig) {
		t.Fatal("wrong semantic signing principal")
	}
	payload["lock"] = "changed"
	if n.VerifyV3(k.P, n.V4SemanticIndex, payload, sig) {
		t.Fatal("mutated semantic payload accepted")
	}
	payload["lock"] = "orig"
	payload["schema_version"] = "ar.semantic_mathlib_index.v1"
	if _, err := n.SignV3(dir, k.P, n.V4SemanticIndex, payload); err == nil || n.VerifyV3(k.P, n.V4SemanticIndex, payload, sig) {
		t.Fatal("wrong semantic schema accepted")
	}
}
