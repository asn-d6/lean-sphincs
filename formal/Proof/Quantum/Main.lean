module

public import Model.Quantum.SufCma
public import Scheme.Spec

/-!
# Proof entry point for the quantum security headlines (temporary stub)

This module exposes the four proof terms imported privately by `Statements/QuantumSecurity.lean`.
It currently uses `sorry` so the model, statements, statement checks, and documentation can be
reviewed and compiled independently; replacing these four proofs with the full QRPM formalization
requires no changes to `Model/Quantum/` or `Statements/QuantumSecurity.lean`.
-/

@[expose] public section

namespace leanSphincs.Proof.Quantum

open scoped ENNReal

theorem qrpmUnforgeabilityStandard_proof (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (maxSignings := 130_687) (maxTotalSignings := none) (q := q)
      (((5400 * P * q ^ 2 + 3456 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (maxSignings := 130_687) (maxTotalSignings := none) (q := q)
        (1 / 2)) := by
  sorry

theorem qrpmUnforgeabilityAutomated_proof (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (maxSignings := 33_981_680) (maxTotalSignings := none) (q := q)
      (((7776 * P * q ^ 2 + 3456 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (maxSignings := 33_981_680) (maxTotalSignings := none) (q := q)
        (1 / 2)) := by
  sorry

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
  sorry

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
  sorry

end leanSphincs.Proof.Quantum
