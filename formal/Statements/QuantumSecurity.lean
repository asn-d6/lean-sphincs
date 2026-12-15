module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanSPHINCS: quantum strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/Quantum/SufCma.lean`) in the quantum random permutation model (QRPM):
one uniform permutation `π` of the 1,600-bit Keccak state serves key generation, signing,
verification, and the adversary. In each of `q` rounds the adversary queries `P` slots in parallel,
choosing forward (`π`) or inverse (`π⁻¹`) coherently in superposition with XOR response registers.
Signing requests are classical, and honest calls are not charged to `q`.

The first two theorems bound single-user security (`maxUsers := 1`); the last two bound multi-user
security for up to `2^40` users, where `maxSignings` limits signing requests for the forged user
only (`signTarget`) and `maxTotalSignings` limits total signing requests across all users
(`signTotal`). Each theorem states a general closed-form bound for all `(P, q)` together with a
concrete `1/2` success guarantee at depth `q ≤ 2^40`. See `SECURITYMODEL.md` for details.
-/

@[expose] public section

namespace leanSphincs

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for the `standard` profile: with at most 130,687
classical signing requests and `q` rounds of `P` parallel coherent `π`/`π⁻¹` slots, gives a
general upper bound for all `(P, q)` and a `1/2` guarantee at `q ≤ 2^40`, `P * q ≤ 2^108`. -/
theorem qrpmUnforgeabilityStandard (P q : ℕ) :
    -- General bound for all widths `P` and depths `q`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (maxSignings := 130_687)
      (maxTotalSignings := fun _ ↦ 130_687) (q := q)
      (((5400 * P * q ^ 2 + 3456 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (maxSignings := 130_687)
        (maxTotalSignings := fun _ ↦ 130_687) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityStandard_proof P q

/-- Single-user QRPM strong unforgeability for the `automated` profile: with at most 33,981,680
classical signing requests and `q` rounds of `P` parallel coherent `π`/`π⁻¹` slots, gives a
general upper bound for all `(P, q)` and a `1/2` guarantee at `q ≤ 2^40`, `P * q ≤ 2^107`. -/
theorem qrpmUnforgeabilityAutomated (P q : ℕ) :
    -- General bound for all widths `P` and depths `q`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (maxSignings := 33_981_680)
      (maxTotalSignings := fun _ ↦ 33_981_680) (q := q)
      (((7776 * P * q ^ 2 + 3456 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (maxSignings := 33_981_680)
        (maxTotalSignings := fun _ ↦ 33_981_680) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityAutomated_proof P q

/-- Multi-user QRPM strong unforgeability for the `standard` profile (`1 ≤ numUsers ≤ 2^40`, at
most 130,687 classical signing requests for the forged user, `q` rounds of `P` parallel coherent
`π`/`π⁻¹` slots), under two total signing caps: `130,687` across all users and `numUsers * 130,687`
across all users (where non-target users may exceed `130,687`). -/
theorem multiUserQrpmUnforgeabilityStandard (P q : ℕ) :
    -- Shared total signing cap across all users (`maxTotalSignings := fun _ ↦ 130_687`)
    ( -- General bound for all widths `P` and depths `q`
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (maxTotalSignings := fun _ ↦ 130_687) (q := q)
        (((7_168 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
      ∧
      -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
          (maxTotalSignings := fun _ ↦ 130_687) (q := q) (1 / 2)))
    ∧
    -- Large total signing cap (`maxTotalSignings := fun n ↦ n * 130_687`; forged user ≤ 130,687)
    ( -- General bound for all widths `P` and depths `q`
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (maxTotalSignings := fun n ↦ n * 130_687) (q := q)
        (((768_759_040 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
      ∧
      -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 91 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
          (maxTotalSignings := fun n ↦ n * 130_687) (q := q) (1 / 2))) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityStandard_proof P q

/-- Multi-user QRPM strong unforgeability for the `automated` profile (`1 ≤ numUsers ≤ 2^40`, at
most 33,981,680 classical signing requests for the forged user, `q` rounds of `P` parallel coherent
`π`/`π⁻¹` slots), under two total signing caps: `33,981,680` across all users and
`numUsers * 33,981,680` across all users (where non-target users may exceed `33,981,680`). -/
theorem multiUserQrpmUnforgeabilityAutomated (P q : ℕ) :
    -- Shared total signing cap across all users (`maxTotalSignings := fun _ ↦ 33_981_680`)
    ( -- General bound for all widths `P` and depths `q`
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (maxTotalSignings := fun _ ↦ 33_981_680) (q := q)
        (((9_873 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
      ∧
      -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
          (maxTotalSignings := fun _ ↦ 33_981_680) (q := q) (1 / 2)))
    ∧
    -- Large total signing cap (`maxTotalSignings := fun n ↦ n * 33_981_680`; forged user ≤ 33,981,680)
    ( -- General bound for all widths `P` and depths `q`
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (maxTotalSignings := fun n ↦ n * 33_981_680) (q := q)
        (((69_234_809 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
      ∧
      -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 94 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
          (maxTotalSignings := fun n ↦ n * 33_981_680) (q := q) (1 / 2))) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityAutomated_proof P q

end leanSphincs
