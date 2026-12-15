module

public import Proof.Qrpm.Multi.Instances
public import Proof.Qrpm.Multi.Tables.Work
import Proof.Qrpm.Multi.Security
import Proof.Qrpm.Multi.Closed

/-! # Coherent estimates for one shared permutation, with either signing policy -/

@[expose] public section

namespace leanSphincs.QuantumEstimates

open QuantumGame Spec
open scoped ENNReal

variable {n P : ℕ}

theorem multiRpmChoiceWin_le (p : Profile) (q B : ℕ) (ht : B ≤ n * p.limit)
    (a : Multi.Adversary n P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q B p.limit a ≤ Multi.Qrpm.curve p n B (2 * P) q :=
  Multi.rpmSecure_widen p (Multi.Qrpm.secure p n B (2 * P) ht) q a

noncomputable def multiRpmScanTerm (mode : Multi.Qrpm.Mode) (P q : ℕ) : Profile → ℝ≥0∞
  | .standard => Multi.Qrpm.c2 mode * (P : ℝ≥0∞) * q * 2^20
  | .automated => Multi.Qrpm.c2 mode * (P : ℝ≥0∞) * q

private theorem largestTier (p : Profile) (l : Multi.Policy) (mode : Multi.Qrpm.Mode)
    (hn : 0 < n) (hu : n ≤ 2^40) (P q : ℕ) :
    Multi.Qrpm.curve p n (Multi.cap p n l) (Parallel.Qrpm.slots mode P) q ≤
      (Multi.Qrpm.c1 p l 3 mode * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + multiRpmScanTerm mode P q p) /
        2^160 + 1 / 2^12 := by
  have scan : multiRpmScanTerm mode P q p =
      Multi.Qrpm.c2 mode * (P : ℝ≥0∞) * q * Stopped.limit p := by
    cases p
    · simp only [multiRpmScanTerm, Stopped.limit, Nat.cast_pow, Nat.cast_ofNat]
    · simp only [multiRpmScanTerm, Stopped.limit, Nat.cast_one, mul_one]
  rw [scan, ENNReal.add_div, one_div]
  simpa only [Nat.cast_mul, Nat.cast_pow, show Multi.Qrpm.floorBits 3 = 12 from rfl] using
    (Multi.Qrpm.curve_closed p l 3 mode (P := P) (q := q) hn hu).trans (min_le_right ..)

theorem multiQrpmCoherentBounds (p : Profile) (l : Multi.Policy) (hn : 0 < n) (hu : n ≤ 2^40)
    (P q : ℕ) :
    Multi.QrpmCoherentSecure p n P q (Multi.cap p n l) p.limit
      ((Multi.Qrpm.c1 p l 3 .coherent * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + multiRpmScanTerm .coherent P q p) /
        2^160 + 1 / 2^12) ∧
    (q ≤ 2^40 → P*q ≤ 2^Multi.Qrpm.depth40Exp p l .coherent →
      Multi.QrpmCoherentSecure p n P q (Multi.cap p n l) p.limit (1 / 2)) := by
  have ht : Multi.cap p n l ≤ n * p.limit := by
    cases l with
    | shared => exact Nat.le_mul_of_pos_left _ hn
    | perUser => exact le_rfl
  refine ⟨fun a ↦ (multiRpmChoiceWin_le p q _ ht a).trans (largestTier p l .coherent hn hu P q), ?_⟩
  intro hq hw a
  rw [one_div]
  exact (multiRpmChoiceWin_le p q _ ht a).trans (Multi.Qrpm.curve_depth40_half_coherent p l hn hu hq hw)

end leanSphincs.QuantumEstimates
