module

public import Model.RandomPermutationModel
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.Quantum.Oracle.ClassicalRead
public import VCVio.Quantum.Oracle.Model

/-!
# The random permutation model with quantum queries

As in the eager model in `Model/RandomPermutationModel.lean`, the scheme and the adversary share
one uniform permutation `π` of the 1,600-bit Keccak state. A forward query maps `(x, y)` to
`(x, y XOR π x)` and an inverse query uses `π⁻¹`. A round acts on all `width` slots at once,
even when their inputs coincide or are entangled with one another or with the adversary's
private workspace. Honest algorithms use the classical oracles of the model.

## External dependencies

- **VCVio** provides the registers and computations (`QReg`, `QComp`, `QuantumComp₂`), oracle
  interfaces (`QuantumOracleSpec`, `uSpec`, `classicalReadSpec`), classical simulation
  (`QComp.coinImpl`, `simulateQ`) and evaluation (`QuantumRuntime`, `SubInstrument`, `SubState.basis`,
  `sampledEvalDist₂`).
- **Mathlib** provides `Equiv.Perm` and `MeasureTheory.Measure`.
-/

@[expose] public section

open _root_.Quantum OracleComp MeasureTheory

namespace leanSphincs.Model.Quantum

/-! ## Queries to the permutation -/

/-- A slot holds the direction bit, the input and the register to XOR the answer into. -/
abbrev Slot := Bool × KeccakState × KeccakState

/-- One coherent call updates all `width` slots in place and returns no classical information. -/
abbrev permutationOracleSpec (width : ℕ) : QuantumOracleSpec.{0, 0} :=
  uSpec Unit fun _ ↦ QReg.of (Fin width → Slot)

/-! ## The oracles of the model and a game's run -/

/-- A register carrying no quantum information. -/
abbrev UnitRegister := QReg.of Unit

/-- A quantum computation with a classical result and no external quantum input or output. -/
abbrev QuantumComp (spec : QuantumOracleSpec.{0, 0}) (α : Type) := QComp spec UnitRegister UnitRegister α

/-- Use the same notation as the classical model for a choice of oracles. -/
@[reducible] scoped instance : Add QuantumOracleSpec.{0, 0} where
  add := QuantumOracleSpec.sum

/-- Coherent permutation queries for the adversary and classical queries for the honest algorithms. -/
abbrev RandomPermutationOracles (width : ℕ) : QuantumOracleSpec.{0, 0} :=
  permutationOracleSpec width + classicalReadSpec (PermutationQuery KeccakState) KeccakState

/-- A classical call of `π` or `π⁻¹`, leaving the held quantum register `B` untouched. -/
noncomputable def queryPermutation {width : ℕ} {B : QReg} (q : PermutationQuery KeccakState) :
    QComp (RandomPermutationOracles width) B B KeccakState :=
  QuantumComp₂.queryBind (.inr q) B (Equiv.punitProd B).symm fun answer ↦
    (QComp.act (SubInstrument.relabel (Equiv.punitProd B))).bind fun _ ↦
      QuantumComp₂.pure answer

/-- Run a classical probabilistic sampler inside a quantum program, leaving `B` untouched. -/
noncomputable def runProb {spec : QuantumOracleSpec.{0, 0}} {B : QReg} {α : Type}
    (sampler : ProbComp α) : QComp spec B B α :=
  simulateQ (QComp.coinImpl spec B) sampler

/-- Run an honest algorithm with uniform coins and classical access to the shared permutation. -/
noncomputable def runClassical {width : ℕ} {B : QReg} {α : Type}
    (algorithm : OracleComp Model.RandomPermutationOracles α) :
    QComp (RandomPermutationOracles width) B B α :=
  simulateQ (QueryImpl.add (QComp.coinImpl _ B) queryPermutation) algorithm

/-! ## The eagerly sampled random permutation -/

/-- Apply `σ` for `false` and `σ⁻¹` for `true` without measuring either the direction or the input.
XOR the answer into the response register lane by lane. The same permutation serves every slot,
with no intervening computation. -/
def permutationOracle (width : ℕ) (σ : Equiv.Perm KeccakState) : Equiv.Perm (Fin width → Slot) :=
  let query : Slot → Slot := fun (inverse, x, y) ↦
    let answer := if inverse then σ.symm x else σ x
    (inverse, x, y.zipWith (· ^^^ ·) answer)
  have twice : Function.Involutive query := by
    rintro ⟨inverse, x, y⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Vector.ext
    intro i hi
    simp [query, UInt64.xor_assoc]
  Equiv.piCongrRight fun _ ↦ twice.toPerm query

/-- The model's oracles answered by a fixed permutation `σ`, shared by both interfaces. -/
noncomputable def permutationImpl (width : ℕ) (σ : Equiv.Perm KeccakState) :
    QuantumRuntime (RandomPermutationOracles width) where
  D := UnitRegister
  init := SubState.basis ()
  step
    | .inl _ => (SubInstrument.relabel (permutationOracle width σ)).frame Unit
    | .inr (.forward x) => SubInstrument.pure (σ x)
    | .inr (.inverse y) => SubInstrument.pure (σ.symm y)

/-- The output distribution of a game run with one uniformly random permutation of `KeccakState`. -/
noncomputable def runWithRandomPermutation {width : ℕ} {α : Type}
    (game : QuantumComp (RandomPermutationOracles width) α) : @Measure α ⊤ :=
  letI : MeasurableSpace α := ⊤
  sampledEvalDist₂ (permutationImpl width) .instruments game (SubState.basis ())

end leanSphincs.Model.Quantum
