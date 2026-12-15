module

public import Proof.Quantum.Results.Pack

/-! # Freshness and signing budgets on a single run

Reassociating a signing entry preserves the exact replay test. Every entry, including a
failed attempt, contributes to exactly one user's count. Thus the sum of the user counts
is the length of the transcript.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

variable {n : ℕ}

/-- Without an explicit total cap, the per-user limits already imply `n * s`. -/
def total (n s : ℕ) (cap : Option ℕ) := cap.getD (n * s)

/-- Use the game's abstract message and signature equality tests for transcript membership. -/
def freshAnswer {M S : Type} [DecidableEq M] [DecidableEq S]
    (f : Fin n × M × S) (log : List ((Fin n × M) × Option S)) : Bool :=
  decide (((f.1, f.2.1), some f.2.2) ∉ log)

/-- Evaluate the model's forgery test and counters on the recorded run. -/
def judge (h : Multi.Honest n) (r : Run n) : Model.Quantum.GameResult n :=
  ⟨(h r.1.1).verify r.1.2 && freshAnswer r.1 r.2.1,
    r.2.2, fun u ↦ r.2.1.countP fun entry ↦ decide (entry.1.1 = u)⟩

private theorem won_iff (h : Multi.Honest n) (r : Run n) :
    (judge h r).won = true ↔ Multi.wins h (Multi.resultOutput (pack r)) := by
  simp only [judge, freshAnswer, Bool.and_eq_true, decide_eq_true_iff, Multi.wins, Multi.resultOutput, pack]
  exact and_congr Iff.rfl (not_congr (List.mem_map_of_injective
    (Equiv.prodAssoc (Fin n) Req Resp).injective (l := r.2.1)
    (a := ((r.1.1, r.1.2.1), some r.1.2.2))).symm)

private theorem userCount_pack (h : Multi.Honest n) (r : Run n) (u : Fin n) :
    Multi.userCount u (pack r) = (judge h r).signCalls u := by
  simp only [Multi.userCount, pack, ← List.countP_eq_length_filter, List.countP_map,
    Function.comp_def, judge]

private theorem sum_counts (log : RawLog n) :
    (∑ u : Fin n, log.countP fun e ↦ decide (e.1.1 = u)) = log.length := by
  induction log with
  | nil => simp
  | cons e log ih => simp [List.countP_cons, Finset.sum_add_distrib, ih]

/-- The model and the multi-user game accept exactly the same runs, with or without a
separate total signing limit. -/
theorem test_iff (h : Multi.Honest n) (s : ℕ) (cap : Option ℕ) (q : ℕ) (r : Run n) :
    ((judge h r).won = true ∧ (judge h r).directCalls ≤ q ∧
      (∀ user, (judge h r).signCalls user ≤ s) ∧
      ∀ limit, cap = some limit → ∑ user, (judge h r).signCalls user ≤ limit) ↔
    Multi.winsWithin h q (total n s cap) s (pack r) := by
  have hsum : (∑ u, (judge h r).signCalls u) = Multi.signCount (pack r) := sum_counts r.2.1
  rw [won_iff, Multi.winsWithin, ← hsum]
  simp only [userCount_pack h]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨hu, hcap⟩
    refine ⟨?_, hu⟩
    cases cap with
    | some limit => exact hcap limit rfl
    | none =>
      calc
        _ ≤ ∑ _u : Fin n, s := Finset.sum_le_sum fun u _ ↦ hu u
        _ = total n s none := by simp [total]
  · rintro ⟨hbound, hu⟩
    refine ⟨hu, ?_⟩
    rintro limit rfl
    exact hbound

end leanSphincs.QuantumGame.ModelBridge
