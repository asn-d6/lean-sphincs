module

public import Proof.Signing.Spec
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanSPHINCS: the costs of the honest parties

Key generation and verification make a fixed number of calls of `π` (`fixedCosts…`). Signing is
bounded for a message chosen by an adversary that sees the public key, makes its own calls of `π`
and `π⁻¹` and asks for earlier signatures, except with a probability linear in those calls
(`signingCost…`).
-/

namespace leanSphincs

open Model
open scoped ENNReal

/-- The standard profile: key generation makes at most 628,746 calls of `π` and a verification at
most 919. -/
theorem fixedCostsStandardUsers : CostsAtMost (Spec.scheme .standard) 628_746 919 :=
  Spec.costsAtMost .standard

/-- The automated profile: key generation makes at most 160,956,416 calls of `π` and a verification
at most 919. -/
theorem fixedCostsAutomatedUsers : CostsAtMost (Spec.scheme .automated) 160_956_416 919 :=
  Spec.costsAtMost .automated

/-- The standard profile: for a message an adversary chooses after at most `q` calls of `π` and
`π⁻¹` and at most 68,500 signatures, the signer returns a signature within 353,698 calls of `π`,
except with probability `(q + 1) · 2^-160`. -/
theorem signingCostStandardUsers :
    SignsWithin (Spec.scheme .standard) (maxSignings := 68_500) (calls := 353_698)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  Signing.specScheme_signsWithin_standard

/-- The automated profile: for a message an adversary chooses after at most `q` calls of `π` and
`π⁻¹` and at most 4,960,000 signatures, the signer returns a signature within 361,941 calls of `π`,
except with probability `(q + 1) · 2^-160`. -/
theorem signingCostAutomatedUsers :
    SignsWithin (Spec.scheme .automated) (maxSignings := 4_960_000) (calls := 361_941)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  Signing.specScheme_signsWithin_automated

end leanSphincs
