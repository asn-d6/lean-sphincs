module

public import Proof.Quantum.Results.Translate
public import Proof.Quantum.Results.Transcript
public import Proof.Qrpm.Multi.One

/-!
# From the scheme's forgery game to the coherent permutation estimates

First compare the two tests on each run at a fixed permutation and seed vector. Then average
with the actual seed law of `Spec.scheme`. For one key, erasing the unique user index also
preserves the exact mass, without a loss in width, rounds or signing requests.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open MeasureTheory OracleComp OracleSpec
open scoped ENNReal

variable {n P : ℕ}

/-- The accepting preimages coincide before averaging, also on subnormalized runs. -/
theorem fixed_win (p : Spec.Profile) (w : Multi.PermWorld n) (s : ℕ) (cap : Option ℕ) (q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    Model.Quantum.forgeryGame (Spec.scheme p) P w.1 w.2 a
        {r | r.won = true ∧ r.directCalls ≤ q ∧ (∀ u, r.signCalls u ≤ s) ∧
          ∀ limit, cap = some limit → ∑ u, r.signCalls u ≤ limit} =
      Multi.winWithin (Multi.choicePermutations P w) (Multi.permHonest p w)
        q (total n s cap) s (translate a) := by
  let : MeasurableSpace (Model.Quantum.GameResult n) := ⊤
  let h := Multi.permHonest p w
  let sign := fun m : Fin n × Req ↦ (h m.1).sign m.2
  let runs := Model.Quantum.runWithCounts P w.1 sign (a (fun u ↦ (h u).pk))
  refine Eq.trans ?_ (run_eq w h a {z | Multi.winsWithin h q (total n s cap) s z})
  dsimp only [Model.Quantum.forgeryGame]
  rw [Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  apply congrArg runs
  ext r
  refine Iff.trans ?_ (test_iff h s cap q r)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, judge, Bool.and_eq_true, decide_eq_true_iff]
  exact Iff.rfl

/-- Independent uniform seed draws give the uniform vector law, including repeated seeds. -/
theorem seeds_mass (p : Spec.Profile) (z : Fin n → Seed) :
    (∏ u, Pr{let sampled ← (Spec.scheme p).sampleSeed}[sampled = z u]) =
      (Fintype.card (Fin n → Seed) : ℝ≥0∞)⁻¹ := by
  change (∏ u, Pr{let sampled ← $ᵗ Seed}[sampled = z u]) = _
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

/-- A specified cap is unchanged. With no total cap, the per-user tests already imply `n * s`. -/
theorem advantage_eq (p : Spec.Profile) (s : ℕ) (cap : Option ℕ) (q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) P s cap q a =
      Multi.rpmChoiceWinWithin p q (total n s cap) s (translate a) := by
  rw [Multi.rpmChoiceWinWithin, Multi.sampledWinWithin_uniform, avg_prod, Model.Quantum.advantage]
  unfold avg
  refine congrArg (fun x : ℝ≥0∞ ↦ (Fintype.card (Equiv.Perm Model.KeccakState) : ℝ≥0∞)⁻¹ * x)
    (Finset.sum_congr rfl fun σ _ ↦ ?_)
  simp only [tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [seeds_mass]
  exact congrArg (_ * ·) (fixed_win p (σ, z) s cap q a)

/-- At one user no signing budget is lost in passing to the single-key estimate. -/
theorem advantage_one (p : Spec.Profile) (s q : ℕ)
    (a : Model.Quantum.Adversary 1 P PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) P s none q a =
      Parallel.rpmChoiceWinWithin p q s (Multi.toParallel (translate a)) := by
  rw [advantage_eq, Multi.rpmChoiceWinWithin_one]
  simp only [total, Option.getD_none, one_mul, min_self]

end leanSphincs.QuantumGame.ModelBridge
