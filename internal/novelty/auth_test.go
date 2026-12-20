package novelty_test

import (
	"bytes"
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	n "autoresearcher/internal/novelty"
	"autoresearcher/internal/novelty/testdata/testkeys"
)

func control(t *testing.T) (*testkeys.Keys, n.Request, n.ClearanceBundle) {
	t.Helper()
	k := testkeys.New(t)
	k.Config.Domain = "optimization"
	path := filepath.Join(t.TempDir(), "Lean.lean")
	if err := os.WriteFile(path, []byte("theorem target : True := trivial\n"), 0600); err != nil {
		t.Fatal(err)
	}
	r := n.Request{Config: k.Config, Path: path, ProblemID: "private-id", Track: "track0", TargetDecl: "target", Kind: n.Lean}
	return k, r, k.Issue(t, r)
}

// Captured with v0.1.0 (8a7cb57), before adding any optional policy fields.
// Only the public halves of the ephemeral test authority are retained here.
func TestFrozenV010(t *testing.T) {
	const policy = `{"allow_private_statement_to_redteam":false,"alphaxiv_tool_names":[],"max_clock_skew_sec":300,"max_ttl_hours":24,"model_family_map":{"served":"openai"},"owner_pub":"qzG0YDjlgljUTMwsJiwE3HJx659O4Jtezvgm+C+kUYg=","redteam_pubs":{"anthropic":"YRSfiO8cfahVoR/UgO0IDnb8nYddoVNbzoOBlyKNcAI=","google":"RewIERA/siWSfFWk5bzQyqaH9zF1m5A00k4Pr/o4xcU=","openai":"OTgb4Qx4coEkhck3ZB8Y11FsBX+5oFBHHj6bVhm1+10="},"require_alphaxiv":false,"schema_version":2,"sweep_pub":"RPsiWlG811tSXY7iV0OFoskrBuFvHXtDh345ZHQORfo="}`
	const receipt = `{"checked_at":"2026-01-01T00:00:00Z","evidence_sha256":"962b4b52c2b5bb65cce9ec32cc121a07dce138e0c18ab832f6f4b0619ff18afc","layer1_verdict":"PASS_NOVEL","layer2_state":"COMPLETE_NO_HITS","manifest_sha256":"8a931d0f397fa6610400574a72eb837fb76c98312faf54201fa7fe80d954a96f","policy_sha256":"e6aa11f9efc21bc19ab016e4bc68bc38471c27e3a9173f37b6e979cfd99ad354","required_sources":[` +
		`{"effective_status":"success","evidence":[],"http_status":200,"query":"public mathematics","source":"arxiv_api"},` +
		`{"effective_status":"success","evidence":[],"http_status":200,"query":"public mathematics","source":"arxiv_rss"},` +
		`{"collected_count":0,"effective_status":"success","evidence":[],"http_status":200,"query":"public mathematics","reported_count":0,"source":"openalex_arxiv"},` +
		`{"collected_count":0,"effective_status":"success","evidence":[],"http_status":200,"query":"public mathematics","reported_count":0,"source":"openalex_works"},` +
		`{"effective_status":"success","evidence":[],"http_status":200,"query":"public mathematics","source":"zbmath_open"}],"schema_version":2,"ttl_hours":1}`
	var p n.Policy
	var s n.SweepReceipt
	for _, tc := range []struct {
		raw string
		dst any
	}{{policy, &p}, {receipt, &s}} {
		if err := n.Decode([]byte(tc.raw), tc.dst); err != nil {
			t.Fatal(err)
		}
		if got, err := n.Canonical(tc.dst); err != nil || string(got) != tc.raw {
			t.Fatalf("v0.1.0 canonical %T changed: %v", tc.dst, err)
		}
	}
	for _, priors := range [][]n.PriorPolicy{nil, {}} {
		for _, aux := range []map[string]string{nil, {}} {
			p.PriorPolicies, p.AuxModelFamilyMap = priors, aux
			got, err := n.Canonical(p)
			if err != nil || string(got) != policy || p.Digest() != s.PolicySHA256 {
				t.Fatal("empty v3 fields changed the frozen v2 signing input", err)
			}
		}
	}
	if p.Digest() != s.PolicySHA256 || fmt.Sprintf("%x", sha256.Sum256([]byte(receipt))) != "11e84475804d3cdafe65ada063dddcc4c09c979448ccd82ef858025c59e6a41b" {
		t.Fatal("v0.1.0 signature inputs changed")
	}
}

func TestAuthenticatedClearance(t *testing.T) {
	t.Parallel()
	k, r, b := control(t)
	now := time.Now().UTC()
	if err := n.VerifyClearance(b, k.P, "google", now); err != nil {
		t.Fatal(err)
	}
	if _, err := n.RequireClearance(t.Context(), r); err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"fake HTTP 200", "modified evidence URL", "family spoof", "expired", "vote before sweep", "vote future", "profile downgrade", "serving model mismatch", "same family", "sweep policy", "vote policy", "missing source", "duplicate source", "bad status", "TTL exceeds policy", "zero TTL", "manifest mismatch", "redteam veto", "missing private binding", "tampered private binding", "mismatched binding decl", "mismatched binding terms", "missing openalex counts"} {
		t.Run(name, func(t *testing.T) {
			b, err := n.LoadBundle(r.Config.ClearancePath)
			if err != nil {
				t.Fatal(err)
			}
			resign := true
			prover := "google"
			switch name {
			case "fake HTTP 200":
				b.SweepSignature = make([]byte, 64)
				resign = false
			case "modified evidence URL":
				b.Sweep.Layer2State = n.WithHits
				b.Sweep.Sources[0].Evidence = []n.Evidence{{Class: n.Related, Title: "work", URL: "https://openalex.org/W1"}}
				k.Sign(&b)
				if err := n.VerifyClearance(b, k.P, prover, now); err != nil {
					t.Fatal(err)
				}
				b.Sweep.Sources[0].Evidence[0].URL += "2"
				resign = false
			case "family spoof":
				b.Vote.Family = "anthropic"
				resign = false
			case "expired":
				b.Sweep.CheckedAt = now.Add(-2 * time.Hour).Format(time.RFC3339)
			case "vote before sweep":
				b.Vote.CheckedAt = now.Add(-time.Minute).Format(time.RFC3339)
			case "vote future":
				b.Vote.CheckedAt = now.Add(301 * time.Second).Format(time.RFC3339)
			case "profile downgrade":
				b.Manifest.DomainProfile = "general-math"
				resign = false
			case "serving model mismatch":
				b.Vote.Family = "anthropic"
			case "same family":
				prover = "openai"
			case "sweep policy":
				b.Sweep.PolicySHA256 = fmt.Sprintf("%064d", 1)
			case "vote policy":
				b.Vote.PolicySHA256 = fmt.Sprintf("%064d", 1)
			case "missing source":
				b.Sweep.Sources = b.Sweep.Sources[1:]
			case "duplicate source":
				b.Sweep.Sources[1] = b.Sweep.Sources[0]
			case "bad status":
				b.Sweep.Sources[0].EffectiveStatus = "failed"
			case "TTL exceeds policy":
				b.Sweep.TTLHours = 25
			case "zero TTL":
				b.Sweep.TTLHours = 0
			case "manifest mismatch":
				b.Vote.ManifestSHA256 = "wrong"
			case "redteam veto":
				b.Vote.Verdict = "PRIOR_ART_FOUND"
			case "missing private binding":
				b.PrivateBinding = nil
				b.PrivateBindingSignature = nil
				resign = false
			case "tampered private binding":
				b.PrivateBindingSignature[0] ^= 0xff
				resign = false
			case "mismatched binding decl":
				b.PrivateBinding.TargetDecl = "other"
			case "mismatched binding terms":
				b.PrivateBinding.PublicSearchTerms = []string{"other term"}
			case "missing openalex counts":
				for i := range b.Sweep.Sources {
					if strings.HasPrefix(b.Sweep.Sources[i].Name, "openalex_") {
						b.Sweep.Sources[i].ReportedCount = nil
						b.Sweep.Sources[i].CollectedCount = nil
					}
				}
			}
			if resign {
				k.Sign(&b)
			}
			if err := n.VerifyClearance(b, k.P, prover, now); err == nil {
				t.Fatal("accepted", name)
			}
			if name == "vote future" {
				// Archival verification uses its own wall clock.
				b.Vote.CheckedAt = time.Now().UTC().Add(305 * time.Second).Format(time.RFC3339)
				k.Sign(&b)
			}
			if name != "expired" && n.VerifyClearanceArchival(b, k.P, prover) == nil {
				t.Fatal("archival verification accepted", name)
			}
		})
	}
	r.Config.Domain = "general-math"
	if _, err := n.RequireClearance(t.Context(), r); err == nil {
		t.Fatal("accepted weaker domain")
	}
}
func TestArchivalSkipsOnlyExpiry(t *testing.T) {
	t.Parallel()
	k, r, b := control(t)
	then := time.Now().UTC().Truncate(time.Second).Add(-3 * time.Hour)
	b.Sweep.CheckedAt = then.Format(time.RFC3339)
	b.Vote.CheckedAt = then.Add(time.Minute).Format(time.RFC3339)
	k.Sign(&b)
	if err := n.VerifyClearance(b, k.P, "google", then.Add(time.Minute)); err != nil {
		t.Fatal(err)
	}
	if err := n.VerifyClearanceArchival(b, k.P, "google"); err != nil {
		t.Fatal(err)
	}
	if n.VerifyClearance(b, k.P, "google", then.Add(time.Hour)) == nil {
		t.Fatal("live clearance valid at expiration boundary")
	}
	testkeys.Write(t, r.Config.ClearancePath, b)
	if _, err := n.RequireClearance(t.Context(), r); err == nil {
		t.Fatal("archival clearance authorized live work")
	}
	for _, sig := range [][]byte{b.SweepSignature, b.VoteSignature, b.PrivateBindingSignature} {
		sig[0] ^= 1
		if n.VerifyClearanceArchival(b, k.P, "google") == nil {
			t.Fatal("archival clearance accepted a corrupt signature")
		}
		sig[0] ^= 1
	}
	expires := then.Add(time.Hour)
	for _, late := range []time.Duration{0, time.Second} {
		b.Vote.CheckedAt = expires.Add(late).Format(time.RFC3339)
		k.Sign(&b)
		if n.VerifyClearanceArchival(b, k.P, "google") == nil || n.VerifyClearance(b, k.P, "google", expires.Add(-time.Second)) == nil {
			t.Fatal("accepted a vote at or after sweep expiry")
		}
	}
}

func TestPolicyMatrixAndSignedFamily(t *testing.T) {
	t.Parallel()
	k, r, old := control(t)
	k.P.RequireAlphaXiv, k.P.RequireSemanticScholar = true, true
	k.P.RequireOpenAlexKey, k.P.RequireCrossref = true, true
	k.P.AllowedRedTeamFamilies = []string{"google", "openai"}
	k.P.ModelFamilyMap["reserved"] = "anthropic"
	testkeys.Write(t, r.Config.PolicyPath, k.P)
	p, err := n.LoadPolicy(r.Config.PolicyPath)
	if err != nil || p.Digest() != k.P.Digest() || !p.RequireSemanticScholar || !p.RequireOpenAlexKey || !p.RequireCrossref || !slices.Equal(p.AllowedRedTeamFamilies, []string{"google", "openai"}) {
		t.Fatal("failed to load complete policy", err)
	}
	reject := func(b n.ClearanceBundle) {
		t.Helper()
		if n.VerifyClearance(b, p, "google", time.Now()) == nil || n.VerifyClearanceArchival(b, p, "google") == nil {
			t.Fatal("unexpected clearance under production policy")
		}
	}
	reject(old)
	// A fresh signature over the old, incomplete matrix does not suffice.
	old.Sweep.PolicySHA256, old.Vote.PolicySHA256 = p.Digest(), p.Digest()
	k.Sign(&old)
	reject(old)
	b := k.Issue(t, r)
	if err := n.VerifyClearance(b, p, "google", time.Now()); err != nil {
		t.Fatal(err)
	}
	b.Vote.Family, b.Vote.ServedModel = "anthropic", "reserved"
	k.Sign(&b)
	reject(b)
	for _, bad := range [][]string{{}, {"unknown"}, {"openai", "openai"}} {
		p.AllowedRedTeamFamilies = bad
		testkeys.Write(t, r.Config.PolicyPath, p)
		if _, err := n.LoadPolicy(r.Config.PolicyPath); err == nil {
			t.Fatal("invalid allowlist accepted")
		}
	}
}

func enrollDeepSeek(t *testing.T, k *testkeys.Keys) {
	t.Helper()
	pub, priv, err := ed25519.GenerateKey(nil)
	if err != nil {
		t.Fatal(err)
	}
	k.Priv["deepseek"] = priv
	k.P.SchemaVersion = 3
	k.P.RedTeamPubs = maps.Clone(k.P.RedTeamPubs)
	k.P.RedTeamPubs["deepseek"] = pub
	k.P.ModelFamilyMap = maps.Clone(k.P.ModelFamilyMap)
	k.P.ModelFamilyMap["deepseek-v4.1-flash"] = "deepseek"
}

func TestPriorPolicyReconstructionAndLiveBoundary(t *testing.T) {
	t.Parallel()
	k, req, _ := control(t)
	k.P.ArchiveManifestSHA256 = strings.Repeat("a", 64)
	k.P.RequireAlphaXiv, k.P.RequireSemanticScholar = true, true
	k.P.RequireOpenAlexKey, k.P.RequireCrossref = true, true
	k.P.AllowPrivate, k.P.MaxTTLHours = true, 18
	k.P.AlphaXivToolNames = []string{"search"}
	k.P.AllowedRedTeamFamilies = []string{"openai", "anthropic"}
	old := k.P
	b := k.Issue(t, req)
	if err := n.VerifyClearance(b, old, "google", time.Now()); err != nil {
		t.Fatal(err)
	}
	enrollDeepSeek(t, k)
	k.P.AllowedRedTeamFamilies = []string{"google", "openai", "deepseek"}
	k.P.PriorPolicies = []n.PriorPolicy{{
		SchemaVersion: 2, Families: []string{"anthropic", "google", "openai"}, ModelFamilyMap: old.ModelFamilyMap,
		ArchiveManifestSHA256: old.ArchiveManifestSHA256, AllowedRedTeamFamilies: old.AllowedRedTeamFamilies,
		RequireAlphaXiv: true, RequireSemanticScholar: true, RequireOpenAlexKey: true, RequireCrossref: true,
		AlphaXivToolNames: old.AlphaXivToolNames, AllowPrivate: true, MaxTTLHours: 18, Skew: 300,
	}}
	testkeys.Write(t, req.Config.PolicyPath, k.P)
	p, err := n.LoadPolicy(req.Config.PolicyPath)
	if err != nil {
		t.Fatal(err)
	}
	eff, err := p.ResolveArchivalPolicy(b)
	if err != nil || eff.Digest() != old.Digest() || eff.RedTeamPubs["deepseek"] != nil {
		t.Fatal("did not reconstruct the exact v2 root", err)
	}
	if err := n.VerifyClearanceArchival(b, p, "google"); err != nil {
		t.Fatal(err)
	}
	if err := n.VerifyClearance(b, p, "google", time.Now()); err == nil || !strings.Contains(err.Error(), "digest mismatch") {
		t.Fatal("fresh historical bundle escaped digest isolation", err)
	}
	if _, err := n.RequireClearance(t.Context(), req); err == nil {
		t.Fatal("prior policy authorized live compute")
	}
	mixed := b
	mixed.Vote.PolicySHA256 = p.Digest()
	if _, err := p.ResolveArchivalPolicy(mixed); err == nil {
		t.Fatal("accepted split sweep and vote policies")
	}
	b.Vote.Family, b.Vote.ServedModel = "deepseek", "deepseek-v4.1-flash"
	k.Sign(&b)
	if err := n.VerifyClearanceArchival(b, p, "google"); err == nil {
		t.Fatal("new family backdated a vote under the v2 digest")
	}
	b.Sweep.PolicySHA256, b.Vote.PolicySHA256 = p.Digest(), p.Digest()
	k.Sign(&b)
	if err := n.VerifyClearance(b, p, "google", time.Now()); err != nil {
		t.Fatal("valid v3 vote rejected", err)
	}
	if eff, err := p.ResolveArchivalPolicy(b); err != nil || eff.Digest() != p.Digest() {
		t.Fatal("current root failed archival selection", err)
	}
}

func TestPolicyV3Validation(t *testing.T) {
	t.Parallel()
	k := testkeys.New(t)
	v2 := k.P
	enrollDeepSeek(t, k)
	pp := n.PriorPolicy{SchemaVersion: 2, Families: []string{"anthropic", "google", "openai"}, ModelFamilyMap: v2.ModelFamilyMap, MaxTTLHours: 24, Skew: 300}
	k.P.PriorPolicies = []n.PriorPolicy{pp}
	for name, change := range map[string]func(*n.Policy){
		"unknown version": func(p *n.Policy) { p.SchemaVersion = 4 },
		"v2 fourth key":   func(p *n.Policy) { p.SchemaVersion, p.PriorPolicies = 2, nil },
		"v2 with history": func(p *n.Policy) { *p = v2; p.PriorPolicies = []n.PriorPolicy{pp} },
		"v2 with aux":     func(p *n.Policy) { *p = v2; p.AuxModelFamilyMap = map[string]string{"aux": "google"} },
		"missing family":  func(p *n.Policy) { delete(p.RedTeamPubs, "deepseek") },
		"wrong family": func(p *n.Policy) {
			p.RedTeamPubs["other"] = p.RedTeamPubs["deepseek"]
			delete(p.RedTeamPubs, "deepseek")
			delete(p.ModelFamilyMap, "deepseek-v4.1-flash")
		},
		"reused owner":        func(p *n.Policy) { p.RedTeamPubs["deepseek"] = p.OwnerPub },
		"reused family":       func(p *n.Policy) { p.RedTeamPubs["deepseek"] = p.RedTeamPubs["google"] },
		"duplicate digest":    func(p *n.Policy) { p.PriorPolicies = append(p.PriorPolicies, pp) },
		"wrong schema":        func(p *n.Policy) { p.PriorPolicies[0].SchemaVersion = 3 },
		"unsorted":            func(p *n.Policy) { p.PriorPolicies[0].Families = []string{"google", "anthropic", "openai"} },
		"duplicate family":    func(p *n.Policy) { p.PriorPolicies[0].Families = append(slices.Clone(pp.Families), "openai") },
		"new family in prior": func(p *n.Policy) { p.PriorPolicies[0].Families = []string{"deepseek", "google", "openai"} },
		"prior allowlist":     func(p *n.Policy) { p.PriorPolicies[0].AllowedRedTeamFamilies = []string{"deepseek"} },
		"prior model":         func(p *n.Policy) { p.PriorPolicies[0].ModelFamilyMap = p.ModelFamilyMap },
		"prior expiry":        func(p *n.Policy) { p.PriorPolicies[0].MaxTTLHours = 25 },
		"prior skew":          func(p *n.Policy) { p.PriorPolicies[0].Skew = 0 },
		"prior pin":           func(p *n.Policy) { p.PriorPolicies[0].ArchiveManifestSHA256 = "bad" },
		"aux unknown":         func(p *n.Policy) { p.AuxModelFamilyMap = map[string]string{"aux": "other"} },
		"aux overlap":         func(p *n.Policy) { p.AuxModelFamilyMap = map[string]string{"served": "google"} },
		"helium alias":        func(p *n.Policy) { p.ModelFamilyMap["provider/GEMINI-Helium-preview"] = "google" },
		"prior helium":        func(p *n.Policy) { p.PriorPolicies[0].ModelFamilyMap = map[string]string{"gemini-helium": "google"} },
	} {
		t.Run(name, func(t *testing.T) {
			p := k.P
			p.RedTeamPubs, p.ModelFamilyMap = maps.Clone(p.RedTeamPubs), maps.Clone(p.ModelFamilyMap)
			p.PriorPolicies = slices.Clone(p.PriorPolicies)
			change(&p)
			testkeys.Write(t, k.Config.PolicyPath, p)
			if _, err := n.LoadPolicy(k.Config.PolicyPath); err == nil {
				t.Fatal("invalid trust root accepted")
			}
		})
	}
	for size := 2; size <= 9; size++ {
		pp.MaxTTLHours = size
		k.P.PriorPolicies = append(k.P.PriorPolicies, pp)
		testkeys.Write(t, k.Config.PolicyPath, k.P)
		if _, err := n.LoadPolicy(k.Config.PolicyPath); (err == nil) != (size <= 8) {
			t.Fatalf("unexpected validation for %d distinct policies: %v", size, err)
		}
	}
}

func TestAuxModelsAreNotScientific(t *testing.T) {
	t.Parallel()
	k, req, _ := control(t)
	const helium = "google-ai-ultra/gemini-helium"
	k.P.AuxModelFamilyMap = map[string]string{"gemini-helium": "google", helium: "google"}
	if _, ok := k.P.AllowsAuxModel(helium); ok {
		t.Fatal("v2 granted auxiliary access")
	}
	enrollDeepSeek(t, k)
	testkeys.Write(t, k.Config.PolicyPath, k.P)
	p, err := n.LoadPolicy(k.Config.PolicyPath)
	if err != nil {
		t.Fatal(err)
	}
	for _, model := range []string{helium, "gemini-helium"} {
		if f, ok := p.AllowsAuxModel(model); !ok || f != "google" || p.ModelToFamily(model) != "" {
			t.Fatal("auxiliary role isolation failed", model)
		}
	}
	for _, model := range []string{"served", "unknown", strings.ToUpper(helium)} {
		if f, ok := p.AllowsAuxModel(model); ok || f != "" {
			t.Fatal("unlisted model granted auxiliary access", model)
		}
	}
	b := k.Issue(t, req)
	b.Vote.Family, b.Vote.ServedModel = "google", helium
	k.Sign(&b)
	if n.VerifyClearance(b, p, "openai", time.Now()) == nil || n.VerifyClearanceArchival(b, p, "openai") == nil {
		t.Fatal("auxiliary model cleared a red-team vote")
	}
}

func TestSnapshotMutation(t *testing.T) {
	_, r, b := control(t)
	s, err := n.ResolveTargetSnapshot(r.Path, r.Kind)
	if err != nil {
		t.Fatal(err)
	}
	if err = os.WriteFile(r.Path, []byte("theorem target : False := by sorry"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err = n.RequireClearance(t.Context(), r); err == nil {
		t.Fatal("mutated input accepted")
	}
	r.Snapshot = s
	a, err := n.RequireClearance(t.Context(), r)
	if err != nil {
		t.Fatal(err)
	}
	path, err := a.MaterializeImmutableTarget(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(path)
	if err != nil || fmt.Sprintf("%x", sha256.Sum256(data)) != b.Manifest.ChallengeSHA256 {
		t.Fatal(err, string(data))
	}
	if err = os.WriteFile(r.Path, []byte("theorem target_abc (Claim : Prop) : Claim := by sorry"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := n.ResolveTargetSnapshot(r.Path, n.Lean); err != n.ErrMissingTarget {
		t.Fatal(err)
	}
}
func TestPolicyAndClosedSchema(t *testing.T) {
	k, r, b := control(t)
	path := r.Config.PolicyPath
	raw, _ := os.ReadFile(path)
	if bytes.Contains(raw, []byte("policy_sha256")) {
		t.Fatal("self-reference")
	}
	expected := fmt.Sprintf("%x", sha256.Sum256(append([]byte("autoresearcher/v6/novelty-policy/v2\x00"), raw...)))
	if expected != k.P.Digest() {
		t.Fatal("policy digest")
	}
	for _, mutation := range []string{`"policy_sha256":"x",`, `"owner_pub":"",`, `"other":false,`} {
		if err := os.WriteFile(path, append([]byte("{"+mutation), raw[1:]...), 0600); err != nil {
			t.Fatal(err)
		}
		if _, err := n.LoadPolicy(path); err == nil {
			t.Fatal(mutation)
		}
	}
	negated := slices.Clone(k.P.RedTeamPubs["google"])
	negated[31] ^= 0x80
	badKeys := [][]byte{k.P.SweepPub, k.P.RedTeamPubs["openai"], negated, k.P.OwnerPub[:31]}
	for _, encoded := range []string{
		strings.Repeat("00", 32),
		"01" + strings.Repeat("00", 31),
		"ec" + strings.Repeat("ff", 30) + "7f",
		"26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
		"c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
		"ed" + strings.Repeat("ff", 30) + "7f",
		"02" + strings.Repeat("00", 31),
	} {
		rawKey, err := hex.DecodeString(encoded)
		if err != nil {
			t.Fatal(err)
		}
		badKeys = append(badKeys, rawKey)
		flipped := slices.Clone(rawKey)
		flipped[31] |= 0x80
		badKeys = append(badKeys, flipped)
	}
	for _, key := range badKeys {
		p := k.P
		p.OwnerPub = key
		testkeys.Write(t, path, p)
		if _, err := n.LoadPolicy(path); err == nil {
			t.Fatalf("unsafe key accepted: %x", key)
		}
	}
	testkeys.Write(t, path, k.P)
	if err := os.Chmod(path, 0666); err != nil {
		t.Fatal(err)
	}
	if _, err := n.LoadPolicy(path); err == nil {
		t.Fatal("writable policy")
	}
	if err := os.Chmod(path, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(path, path+".link"); err != nil {
		t.Fatal(err)
	}
	if _, err := n.LoadPolicy(path + ".link"); err == nil {
		t.Fatal("symlink")
	}
	wire, _ := n.Canonical(b)
	var altered n.ClearanceBundle
	for _, key := range []string{"reviewer_family", "family"} {
		if err := n.Decode([]byte(strings.Replace(string(wire), `"family":`, `"`+key+`":"google","family":`, 1)), &altered); err == nil {
			t.Fatal(key)
		}
	}
}
func TestArchiveRequiresAuthenticationAndMembership(t *testing.T) {
	k, r, b := control(t)
	r.VerifyOnly = true
	r.Config.ClearancePath = ""
	r.Config.ReplayArchive = true
	r.Config.ArchiveManifest = filepath.Join(t.TempDir(), "archive.json")

	check := func(want bool) {
		t.Helper()
		auth, err := n.RequireClearance(t.Context(), r)
		if (err == nil) != want || auth.Archive() != want {
			t.Fatalf("RequireClearance err=%v archive=%v, want ok=%v", err, auth.Archive(), want)
		}
	}

	// Case 1: Match (v3 schema, matching challenge_sha256 + target_decl) — both pinned and owner-signed.
	m := n.ArchiveManifest{
		SchemaVersion: 3,
		Entries: []n.ArchiveEntry{
			{ChallengeSHA256: b.Manifest.ChallengeSHA256, TargetDecl: r.TargetDecl},
		},
	}
	testkeys.Write(t, r.Config.ArchiveManifest, m)
	check(false) // unpinned & unsigned
	raw, _ := os.ReadFile(r.Config.ArchiveManifest)
	p := k.P
	p.ArchiveManifestSHA256 = fmt.Sprintf("%x", sha256.Sum256(raw))
	testkeys.Write(t, r.Config.PolicyPath, p)
	check(true) // policy-pinned v3 match
	testkeys.Write(t, r.Config.PolicyPath, k.P)
	testkeys.Write(t, r.Config.ArchiveManifest, n.ArchiveEnvelope{Manifest: m, Signature: testkeys.SignArchive(k.Priv["owner"], m)})
	check(true) // owner-signed v3 match
	r.VerifyOnly = false
	check(false) // replay only allowed for VerifyOnly
	r.VerifyOnly = true

	// Case 2: Decl mismatch (same challenge_sha256, different target_decl) -> fail closed (both signed & pinned).
	mWrongDecl := n.ArchiveManifest{
		SchemaVersion: 3,
		Entries: []n.ArchiveEntry{
			{ChallengeSHA256: b.Manifest.ChallengeSHA256, TargetDecl: "different_target"},
		},
	}
	testkeys.Write(t, r.Config.ArchiveManifest, n.ArchiveEnvelope{Manifest: mWrongDecl, Signature: testkeys.SignArchive(k.Priv["owner"], mWrongDecl)})
	check(false)
	testkeys.Write(t, r.Config.ArchiveManifest, mWrongDecl)
	raw, _ = os.ReadFile(r.Config.ArchiveManifest)
	p = k.P
	p.ArchiveManifestSHA256 = fmt.Sprintf("%x", sha256.Sum256(raw))
	testkeys.Write(t, r.Config.PolicyPath, p)
	check(false)
	testkeys.Write(t, r.Config.PolicyPath, k.P)

	// Case 3: Legacy v2 manifest (challenge_sha256s OR schema_version:2 with v2/v3 signatures or pin) -> strictly rejected.
	type legacyV2 struct {
		SchemaVersion int      `json:"schema_version"`
		Hashes        []string `json:"challenge_sha256s"`
	}
	type legacyEnv struct {
		Manifest  legacyV2 `json:"manifest"`
		Signature []byte   `json:"signature"`
	}
	leg := legacyV2{SchemaVersion: 2, Hashes: []string{b.Manifest.ChallengeSHA256}}
	testkeys.Write(t, r.Config.ArchiveManifest, leg)
	raw, _ = os.ReadFile(r.Config.ArchiveManifest)
	p = k.P
	p.ArchiveManifestSHA256 = fmt.Sprintf("%x", sha256.Sum256(raw))
	testkeys.Write(t, r.Config.PolicyPath, p)
	check(false)
	testkeys.Write(t, r.Config.PolicyPath, k.P)
	testkeys.Write(t, r.Config.ArchiveManifest, legacyEnv{Manifest: leg, Signature: testkeys.Sign(k.Priv["owner"], "archive-manifest", leg)})
	check(false)
	// Also reject schema_version:2 with v3 entries layout and v3 domain signature.
	mBadVer := m
	mBadVer.SchemaVersion = 2
	testkeys.Write(t, r.Config.ArchiveManifest, n.ArchiveEnvelope{Manifest: mBadVer, Signature: testkeys.SignArchive(k.Priv["owner"], mBadVer)})
	check(false)
	// Also reject v3 manifest signed with legacy v2 domain separator.
	testkeys.Write(t, r.Config.ArchiveManifest, n.ArchiveEnvelope{Manifest: m, Signature: testkeys.Sign(k.Priv["owner"], "archive-manifest", m)})
	check(false)

	// Case 4: Malformed entries (empty entries, invalid hex hash, invalid target_decl, bad entry alongside valid entry, unknown JSON member).
	malformed := []n.ArchiveManifest{
		{SchemaVersion: 3, Entries: []n.ArchiveEntry{}},
		{SchemaVersion: 3, Entries: []n.ArchiveEntry{{ChallengeSHA256: "not-a-hash", TargetDecl: r.TargetDecl}}},
		{SchemaVersion: 3, Entries: []n.ArchiveEntry{{ChallengeSHA256: b.Manifest.ChallengeSHA256, TargetDecl: "bad decl!"}}},
		{SchemaVersion: 3, Entries: []n.ArchiveEntry{
			{ChallengeSHA256: b.Manifest.ChallengeSHA256, TargetDecl: r.TargetDecl},
			{ChallengeSHA256: "INVALID", TargetDecl: "other"},
		}},
		{SchemaVersion: 3, Entries: []n.ArchiveEntry{{ChallengeSHA256: strings.Repeat("0", 64), TargetDecl: r.TargetDecl}}},
	}
	for i, bad := range malformed {
		testkeys.Write(t, r.Config.ArchiveManifest, n.ArchiveEnvelope{Manifest: bad, Signature: testkeys.SignArchive(k.Priv["owner"], bad)})
		if auth, err := n.RequireClearance(t.Context(), r); err == nil || auth.Archive() {
			t.Fatalf("malformed archive[%d] accepted", i)
		}
	}
	badJSON := []byte(fmt.Sprintf(`{"entries":[{"challenge_sha256":%q,"target_decl":%q,"extra":1}],"schema_version":3}`, b.Manifest.ChallengeSHA256, r.TargetDecl))
	if err := os.WriteFile(r.Config.ArchiveManifest, badJSON, 0600); err != nil {
		t.Fatal(err)
	}
	p = k.P
	p.ArchiveManifestSHA256 = fmt.Sprintf("%x", sha256.Sum256(badJSON))
	testkeys.Write(t, r.Config.PolicyPath, p)
	check(false)
}

func TestRequireClearanceBlocksDNDChallenge(t *testing.T) {
	k := testkeys.New(t)
	k.Config.Domain = "optimization"
	path := filepath.Join(t.TempDir(), "Challenge.lean")
	if err := os.WriteFile(path, []byte("namespace Challenge\ndef riemann_hypothesis : Prop := True\nend Challenge\n"), 0600); err != nil {
		t.Fatal(err)
	}
	r := n.Request{Config: k.Config, Path: path, ProblemID: "innocent-id", Track: "track0", TargetDecl: "riemann_hypothesis", Kind: n.Lean}
	k.Issue(t, r)
	if _, err := n.RequireClearance(t.Context(), r); err == nil {
		t.Fatal("RequireClearance accepted DND-blocked Challenge.lean")
	}
}

func TestEvolutionRejectsPrivateChallengeBinding(t *testing.T) {
	k := testkeys.New(t)
	k.Config.Domain = "optimization"
	evalPath := filepath.Join(t.TempDir(), "evaluators.py")
	if err := os.WriteFile(evalPath, []byte("def evaluate():\n    return 1\n"), 0600); err != nil {
		t.Fatal(err)
	}
	r := n.Request{
		Config:      k.Config,
		Path:        evalPath,
		ProblemID:   "evo-private-test",
		Track:       "track0",
		Kind:        n.Evolution,
		EvaluatorID: "eval_v1",
		Params:      map[string]any{"method": "cma", "problemDim": 4},
	}
	b := k.Issue(t, r)
	now := time.Now().UTC()
	if b.PrivateBinding != nil || len(b.PrivateBindingSignature) != 0 {
		t.Fatal("expected absent private binding for Evolution")
	}
	if err := n.VerifyClearance(b, k.P, "google", now); err != nil {
		t.Fatal(err)
	}
	// Attaching a private binding when Kind != Lean must fail closed.
	binding := &n.PrivateChallengeBinding{
		SchemaVersion:     1,
		ChallengeSHA256:   strings.Repeat("a", 64),
		TargetDecl:        "target",
		PublicSearchTerms: b.Manifest.PublicSearchTerms,
	}
	b.PrivateBinding = binding
	b.PrivateBindingSignature = testkeys.SignPrivateBinding(k.Priv["owner"], *binding)
	if err := n.VerifyClearance(b, k.P, "google", now); err == nil {
		t.Fatal("VerifyClearance accepted private binding for Evolution manifest")
	}
}
func TestRegistryExtensions(t *testing.T) {
	for _, id := range []string{"D1", "d1.P1", "hyp-o8-1d-sion-zero-gap", "wowii-conj-402"} {
		v, err := n.Layer1(n.CandidateManifest{ProblemID: id}, "")
		if err != nil || v.Verdict != n.Duplicate {
			t.Fatal(id, v, err)
		}
	}
	m := n.CandidateManifest{ProblemID: "fresh", Statement: "distinct-pair compatibility at a cost bound"}
	if v, e := n.Layer1(m, ""); e != nil || v.Verdict != n.Duplicate {
		t.Fatal(v, e)
	}
	m.Statement = ""
	m.ParentWorkDOIs = []string{"10.48550/arxiv.2602.16465"}
	file := filepath.Join(t.TempDir(), "published")
	if err := os.WriteFile(file, []byte(`{"schema_version":"ar.published.v1","entries":[{"id":"10.48550/arxiv.2602.16465","title":"Other","aliases":["paper"],"challenge_sha256s":[]}]}`), 0600); err != nil {
		t.Fatal(err)
	}
	if v, e := n.Layer1(m, file); e != nil || v.Verdict != n.Pass {
		t.Fatal(v, e)
	}
	m.Title = "Other"
	if v, e := n.Layer1(m, file); e != nil || v.Verdict != n.Duplicate {
		t.Fatal(v, e)
	}
}
