package novelty

import (
	"crypto/ed25519"
	"errors"
	"math/big"
	"slices"
)

// Reject invalid points and small-order keys at enrollment. For Ed25519,
// x^2 = 121666(y^2 - 1)/(121666 - 121665*y^2) mod p, where p = 2^255 - 19.
// Points of order dividing eight have x=0, y=0 or y(2P)=0 (x^2 + y^2 = 0).
// Returning canonical y (without the x sign bit) also rejects enrolling both
// a public key and its negation.
func ed25519KeyID(key []byte) (string, error) {
	if len(key) != ed25519.PublicKeySize {
		return "", errors.New("expected Ed25519 public key")
	}
	le := slices.Clone(key)
	le[31] &= 127
	slices.Reverse(le)
	y := new(big.Int).SetBytes(le)
	one := big.NewInt(1)
	p := new(big.Int).Sub(new(big.Int).Lsh(one, 255), big.NewInt(19))
	y2 := new(big.Int).Mul(y, y)
	den := new(big.Int).Mul(big.NewInt(121665), y2)
	den.Sub(big.NewInt(121666), den)
	if y.Sign() == 0 || y.Cmp(p) >= 0 || den.ModInverse(den, p) == nil {
		return "", errors.New("invalid Ed25519 public key")
	}
	x2 := new(big.Int).Sub(y2, one)
	x2.Mul(x2, big.NewInt(121666)).Mul(x2, den).Mod(x2, p)
	if big.Jacobi(x2, p) != 1 || y2.Add(y2, x2).Mod(y2, p).Sign() == 0 {
		return "", errors.New("invalid or weak Ed25519 public key")
	}
	return string(le), nil
}

// The sorted inventory is also the only valid family projection for a prior policy.
func policyFamilies(version int) []string {
	switch version {
	case 2:
		return []string{"anthropic", "google", "openai"}
	case 3:
		return []string{"anthropic", "deepseek", "google", "openai"}
	}
	return nil
}

func validatePolicyKeys(p Policy) error {
	families := policyFamilies(p.SchemaVersion)
	if families == nil || len(p.RedTeamPubs) != len(families) {
		return errors.New("invalid policy family inventory")
	}
	keys := [][]byte{p.SweepPub, p.OwnerPub}
	for _, family := range families {
		keys = append(keys, p.RedTeamPubs[family])
	}
	used := make(map[string]bool, len(keys))
	for _, key := range keys {
		id, err := ed25519KeyID(key)
		if err != nil {
			return err
		}
		if used[id] {
			return errors.New("policy requires independent Ed25519 keys")
		}
		used[id] = true
	}
	return nil
}
