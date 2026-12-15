module

public import Proof.Quantum.Results.Translate
public import Proof.Quantum.Results.Transcript
public import Proof.Qrpm.Multi.One
import Proof.Quantum.Results.HonestCalls
import Proof.Quantum.Results.SeedVector

/-!
# From the scheme's forgery game to the coherent permutation estimates

First compare the two tests on each run at a fixed permutation and seed vector. Then average
with the actual seed law of `Spec.scheme`. For one key, erasing the unique user index also
preserves the exact mass, without a loss in width, rounds or signing requests.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open MeasureTheory _root_.Quantum
open scoped ENNReal

variable {n P : ℕ}

private def accepts (s : ℕ) (cap : Option ℕ) (q : ℕ) : Set (Model.Quantum.GameResult n) :=
  {r | r.won = true ∧ r.directCalls ≤ q ∧ (∀ u, r.signCalls u ≤ s) ∧
    ∀ limit, cap = some limit → ∑ u, r.signCalls u ≤ limit}

/-- Relabelling recorded runs by the verification test preserves the accepting event. -/
private theorem fixed_win (p : Spec.Profile) (w : Multi.PermWorld n) (s : ℕ) (cap : Option ℕ)
    (q : ℕ) (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    letI : MeasurableSpace (Model.Quantum.GameResult n) := ⊤
    let h := Multi.permHonest p w
    let sk := fun u ↦ (deterministic w.1 ((Spec.scheme p).generateKeys (w.2 u))).2
    let x := Model.Quantum.runAdversary (Spec.scheme p) sk (a (fun u ↦ (h u).pk))
    (Model.Quantum.permutationRuntime P w.1).evalDist₂ .instruments
        (x.map (judge h)) (SubState.basis ()) (accepts s cap q) =
      Multi.winWithin (Multi.choicePermutations P w) h q (total n s cap) s (translate a) := by
  let : MeasurableSpace (Model.Quantum.GameResult n) := ⊤
  let : MeasurableSpace (Run n) := ⊤
  intro h sk x
  refine Eq.trans ?_ (run_eq p w h sk (fun A u m ↦ run_sign P w.1 p (sk u) m (B := A)) a
    {z | Multi.winsWithin h q (total n s cap) s z})
  have tests : judge h ⁻¹' accepts s cap q = pack ⁻¹' {z | Multi.winsWithin h q (total n s cap) s z} :=
    Set.ext (test_iff h s cap q)
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map, SubInstrument.outcomeMeasure_map_eq_map
    (f := judge h) measurable_from_top, Measure.map_apply measurable_from_top
    MeasurableSpace.measurableSet_top, tests]
  rfl

/-- A specified cap is unchanged. With no total cap, the per-user tests already imply `n * s`. -/
theorem advantage_eq (p : Spec.Profile) (s : ℕ) (cap : Option ℕ) (q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) P s cap q a =
      Multi.rpmChoiceWinWithin p q (total n s cap) s (translate a) := by
  rw [Multi.rpmChoiceWinWithin, Multi.sampledWinWithin_uniform, avg_prod, Model.Quantum.advantage]
  let : MeasurableSpace (Model.Quantum.GameResult n) := ⊤
  change avg (fun σ : Equiv.Perm Model.KeccakState ↦
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
      (Model.Quantum.forgeryGame (Spec.scheme p) P a) (SubState.basis ()) (accepts s cap q)) = _
  refine avg_congr fun σ ↦ ?_
  rw [Model.Quantum.forgeryGame, QuantumComp₂.bind_eq]
  rw [seed_vector (n := n) (P := P) σ p
    (fun z ↦ Model.Quantum.runClassical ((Spec.scheme p).generateKeys z))
    (fun z ↦ deterministic σ ((Spec.scheme p).generateKeys z))
    (fun z ↦ run_generate P σ p z)]
  refine avg_congr fun z ↦ Eq.trans ?_ (fixed_win p (σ, z) s cap q a)
  simp only [QuantumRuntime.evalDist₂, QuantumComp₂.bind_eq, QuantumRuntime.run₂_bind,
    run_verify, SubInstrument.pure_bind, QuantumComp₂.pure_eq, QuantumRuntime.run₂_pure,
    QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
  rfl

/-- At one user no signing budget is lost in passing to the single-key estimate. -/
theorem advantage_one (p : Spec.Profile) (s q : ℕ)
    (a : Model.Quantum.Adversary 1 P PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) P s none q a =
      Parallel.rpmChoiceWinWithin p q s (Multi.toParallel (translate a)) := by
  rw [advantage_eq, Multi.rpmChoiceWinWithin_one]
  simp only [total, Option.getD_none, one_mul, min_self]

end leanSphincs.QuantumGame.ModelBridge
