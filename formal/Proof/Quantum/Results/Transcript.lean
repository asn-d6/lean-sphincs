module

public import Proof.Quantum.Results.Pack

/-! # Freshness and signing budgets on a single run

Reassociating a signing entry preserves the exact replay test and the number of attempts
for the forged user. The transcript length counts all attempts, including failed ones.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

variable {n : ℕ}

/-- Use the game's abstract message and signature equality tests for transcript membership. -/
def freshAnswer {M S : Type} [DecidableEq M] [DecidableEq S]
    (f : Fin n × M × S) (log : List ((Fin n × M) × Option S)) : Bool :=
  decide (((f.1, f.2.1), some f.2.2) ∉ log)

/-- Evaluate the model's forgery test and counters on the recorded run. -/
def judge (h : Multi.Honest n) (r : Run n) : Model.Quantum.GameResult :=
  ⟨(h r.1.1).verify r.1.2 && freshAnswer r.1 r.2.1,
    r.2.2, r.2.1.length, r.2.1.countP fun entry ↦ decide (entry.1.1 = r.1.1)⟩

private theorem won_iff (h : Multi.Honest n) (r : Run n) :
    (judge h r).won = true ↔ Multi.wins h (Multi.resultOutput (pack r)) := by
  simp only [judge, freshAnswer, Bool.and_eq_true, decide_eq_true_iff, Multi.wins, Multi.resultOutput, pack]
  exact and_congr Iff.rfl (not_congr (List.mem_map_of_injective
    (Equiv.prodAssoc (Fin n) Req Resp).injective (l := r.2.1)
    (a := ((r.1.1, r.1.2.1), some r.1.2.2))).symm)

private theorem userCount_pack (h : Multi.Honest n) (r : Run n) :
    Multi.userCount (pack r).1.1.1 (pack r) = (judge h r).signTarget := by
  rw [Multi.userCount, ← List.countP_eq_length_filter, pack, List.countP_map]
  rfl

/-- Both games count all attempts toward `B` and only the forged user's attempts toward `s`. -/
theorem test_iff (h : Multi.Honest n) (s B q : ℕ) (r : Run n) :
    ((judge h r).won = true ∧ (judge h r).directCalls ≤ q ∧
      (judge h r).signTarget ≤ s ∧ (judge h r).signTotal ≤ B) ↔
    Multi.winsWithin h q B s (pack r) := by
  rw [won_iff, Multi.winsWithin, userCount_pack h]
  exact and_congr Iff.rfl (and_congr Iff.rfl and_comm)

end leanSphincs.QuantumGame.ModelBridge
