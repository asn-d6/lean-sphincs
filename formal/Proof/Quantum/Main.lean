module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Results.ModelBridge
import Proof.Quantum.Results.ParallelQrpm
import Proof.Quantum.Results.MultiQrpm

/-!
# Coherent permutation bounds for the scheme

The model counts only successful runs within the specified budgets. Transport their mass to
one of the two coherent experiments before applying either the polynomial estimate or its
sharper work threshold. The one-key case uses the tighter single-key estimate.
-/

@[expose] public section

namespace leanSphincs.Proof.Quantum

open QuantumGame QuantumEstimates
open scoped ENNReal

private theorem single (p : Spec.Profile) (P q : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Parallel.Adversary P Parallel.RpmC, Parallel.rpmChoiceWinWithin p q p.limit a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) 1 P p.limit none q b := by
  intro n hn hu
  obtain rfl := Nat.le_antisymm hu hn
  intro a
  rw [ModelBridge.advantage_one]
  exact h _

private def signingCap (p : Spec.Profile) : Multi.Policy → Option ℕ
  | .shared => some p.limit
  | .perUser => none

private theorem many (p : Spec.Profile) (policy : Multi.Policy) (P q : ℕ) {b : ℝ≥0∞}
    (h : ∀ n : ℕ, 0 < n → n ≤ 2^40 →
      Multi.QrpmCoherentSecure p n P q (Multi.cap p n policy) p.limit b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) (2^40) P p.limit (signingCap p policy) q b := by
  intro n hn hu a
  rw [ModelBridge.advantage_eq]
  have hcap : ModelBridge.total n p.limit (signingCap p policy) = Multi.cap p n policy := by
    cases policy <;> rfl
  rw [hcap]
  exact h n hn hu _

theorem qrpmUnforgeabilityStandard_proof (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (maxSignings := 130_687) (maxTotalSignings := none) (q := q)
      (((5400 * P * q ^ 2 + 3456 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (maxSignings := 130_687) (maxTotalSignings := none) (q := q)
        (1 / 2)) := by
  constructor
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    exact single .standard P q (parallelRpmChoiceWin_standard_closed P q)
  · intro hq hw
    rw [one_div]
    exact single .standard P q (parallelRpmChoiceWin_depth40_half .standard P q hq hw)

theorem qrpmUnforgeabilityAutomated_proof (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (maxSignings := 33_981_680) (maxTotalSignings := none) (q := q)
      (((7776 * P * q ^ 2 + 3456 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (maxSignings := 33_981_680) (maxTotalSignings := none) (q := q)
        (1 / 2)) := by
  constructor
  · push_cast
    exact single .automated P q (parallelRpmChoiceWin_automated_closed P q)
  · intro hq hw
    rw [one_div]
    exact single .automated P q (parallelRpmChoiceWin_depth40_half .automated P q hq hw)

theorem multiUserQrpmUnforgeabilityStandard_proof (P q : ℕ) :
    (Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (maxTotalSignings := some 130_687) (q := q)
        (((7_168 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
          (maxTotalSignings := some 130_687) (q := q) (1 / 2))) ∧
    (Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (maxTotalSignings := none) (q := q)
        (((768_759_040 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 91 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
          (maxTotalSignings := none) (q := q) (1 / 2))) := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  constructor
  · constructor
    · exact many .standard .shared P q fun _ hn hu ↦
        (multiQrpmCoherentBounds .standard .shared hn hu P q).1
    · intro hq hw
      exact many .standard .shared P q fun _ hn hu ↦
        (multiQrpmCoherentBounds .standard .shared hn hu P q).2 hq hw
  · constructor
    · exact many .standard .perUser P q fun _ hn hu ↦
        (multiQrpmCoherentBounds .standard .perUser hn hu P q).1
    · intro hq hw
      exact many .standard .perUser P q fun _ hn hu ↦
        (multiQrpmCoherentBounds .standard .perUser hn hu P q).2 hq hw

theorem multiUserQrpmUnforgeabilityAutomated_proof (P q : ℕ) :
    (Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (maxTotalSignings := some 33_981_680) (q := q)
        (((9_873 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
          (maxTotalSignings := some 33_981_680) (q := q) (1 / 2))) ∧
    (Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (maxTotalSignings := none) (q := q)
        (((69_234_809 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 94 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
          (maxTotalSignings := none) (q := q) (1 / 2))) := by
  push_cast
  constructor
  · constructor
    · exact many .automated .shared P q fun _ hn hu ↦
        (multiQrpmCoherentBounds .automated .shared hn hu P q).1
    · intro hq hw
      exact many .automated .shared P q fun _ hn hu ↦
        (multiQrpmCoherentBounds .automated .shared hn hu P q).2 hq hw
  · constructor
    · exact many .automated .perUser P q fun _ hn hu ↦
        (multiQrpmCoherentBounds .automated .perUser hn hu P q).1
    · intro hq hw
      exact many .automated .perUser P q fun _ hn hu ↦
        (multiQrpmCoherentBounds .automated .perUser hn hu P q).2 hq hw

end leanSphincs.Proof.Quantum
