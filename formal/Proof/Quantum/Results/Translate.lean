module

public import Proof.Quantum.Results.Pack

/-!
# Counted runs of the multi-user parallel permutation game

Each permutation call uses one parallel layer. Signing calls expose the user and message
as separate port arguments. Packing the result makes the same change to each log entry
and records the length of the log as the total number of signing attempts.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open _root_.Quantum IPFunctor MeasureTheory

variable {n P : ℕ}

/- The layer registers have the same basis and `Fintype`, but their `DecidableEq`
instances are built differently. Transport the whole adversary once, rather than casting
the workspace at each call. -/
abbrev layerPorts (d : DecidableEq (Fin P → Model.Quantum.Slot)) : (Fin P → Unit) → QReg :=
  fun _ ↦ @QReg.of (Fin P → Model.Quantum.Slot) _ d

abbrev modelDecEq (P : ℕ) := ((Model.Quantum.QuantumPermutationOracles P).In ()).decEq

abbrev parallelDecEq (P : ℕ) := (Parallel.reg P Parallel.RpmC (fun _ ↦ ())).decEq

def changeDecEq {d d' : DecidableEq (Fin P → Model.Quantum.Slot)} (e : d = d')
    (a : Multi.TaggedAdversary n (layerPorts d)) : Multi.TaggedAdversary n (layerPorts d') :=
  e ▸ a

private theorem countLawOf_changeDecEq {d d' : DecidableEq (Fin P → Model.Quantum.Slot)}
    (e : d = d') (w : Multi.PermWorld n) (h : Multi.Honest n)
    (a : Multi.TaggedAdversary n (layerPorts d)) :
    Multi.countLawOf (unitaryOracle (fun _ ↦ Model.Quantum.permutationOracle P w.1)) h a =
      Multi.countLawOf (unitaryOracle (fun _ ↦ Model.Quantum.permutationOracle P w.1)) h
        (changeDecEq e a) := by
  cases e
  rfl

/-- Keep each local operation, workspace decomposition and continuation unchanged. -/
def translateProgram {B : QReg} {α : Type} :
    {A : QReg} → QComp (Model.Quantum.gameSpec P (Fin n × Req) Resp) A B α →
      QComp (Multi.taggedSpec n (layerPorts (modelDecEq P))) A B α
  | _, .pure x => .pure x
  | _, .liftBind (.prim op) k => .liftBind (.prim op) fun b ↦ translateProgram (k b)
  | _, .liftBind (.query (.inl _) E e) k =>
      .liftBind (.query (.direct (fun _ ↦ ())) E e) fun b ↦ translateProgram (k b)
  | _, .liftBind (.query (.inr m) E e) k =>
      .liftBind (.query (.sign m.1 m.2) E e) fun b ↦ translateProgram (k b)

/-- Give the adversary the same public keys, with one direct port per parallel layer. -/
def translate (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    Multi.Adversary n P Parallel.RpmC :=
  changeDecEq (Subsingleton.elim (modelDecEq P) (parallelDecEq P))
    (fun pk ↦ translateProgram (a pk))

private noncomputable def modelRuntime (P : ℕ) (w : Multi.PermWorld n) (h : Multi.Honest n) :=
  Multi.runtimeOf (unitaryOracle (R := layerPorts (modelDecEq P))
    (fun _ ↦ Model.Quantum.permutationOracle P w.1)) (fun u ↦ (h u).sign)

private theorem run_translateProgram (w : Multi.PermWorld n) (h : Multi.Honest n)
    {A B : QReg} {α : Type} (x : QComp (Model.Quantum.gameSpec P (Fin n × Req) Resp) A B α) :
    (Model.Quantum.gameOracles P w.1 (fun m : Fin n × Req ↦ (h m.1).sign m.2)).run₂
        .instruments x =
      (modelRuntime P w h).run₂ .instruments (translateProgram x) := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a => rfl
  | primBind A B op k ih =>
    change _ = (modelRuntime P w h).run₂ .instruments
      (QuantumComp₂.primBind op fun b ↦ translateProgram (k b))
    rw [QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind A B i E e k ih =>
    cases i with
    | inl _ =>
      change _ = (modelRuntime P w h).run₂ .instruments
        (QuantumComp₂.queryBind (.direct (fun _ ↦ ())) E e fun b ↦ translateProgram (k b))
      erw [QuantumRuntime.run₂_queryBind, QuantumRuntime.run₂_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)
    | inr m =>
      change _ = (modelRuntime P w h).run₂ .instruments
        (QuantumComp₂.queryBind (.sign m.1 m.2) E e fun b ↦ translateProgram (k b))
      erw [QuantumRuntime.run₂_queryBind, QuantumRuntime.run₂_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)

/-- The signing charge starts at the length of the prefix: every request appends one
entry, even when its answer is `none`. -/
private theorem translate_record {A : QReg}
    (x : QComp (Model.Quantum.gameSpec P (Fin n × Req) Resp) A UnitRegister (Multi.Forgery n))
    (log : RawLog n) (calls : ℕ) :
    (translateProgram (Model.Quantum.runWithCounts.record P x log calls)).map pack =
      countFrom (Multi.charge Multi.direct) (Multi.charge Multi.signing) countLeaf
        (Multi.logSigns (fun _ l t ↦ ⟨l.1, (l.2, t)⟩) (translateProgram x)
          (log.map fun e ↦ (e.1.1, e.1.2, e.2))) (calls, log.length) := by
  induction x using IFreeM.inductionOn generalizing log calls with
  | pure _ l =>
    rcases l with ⟨rfl, f⟩
    rfl
  | liftBind _ c k ih =>
    rcases c with op | ⟨_ | m, E, e⟩
    · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b log calls)
    · exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b log (calls + 1))
    · refine congrArg (IFreeM.liftBind _) (funext fun b ↦ ?_)
      refine (ih b (log ++ [(m, b.down)]) calls).trans ?_
      rw [List.map_append, List.length_append, List.length_singleton]
      rfl

private theorem run_map_eq (w : Multi.PermWorld n) (h : Multi.Honest n)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    @Measure.map _ _ ⊤ ⊤ pack (Model.Quantum.runWithCounts P w.1
      (fun m : Fin n × Req ↦ (h m.1).sign m.2) (a (fun u ↦ (h u).pk))) =
      Multi.countLawOf (Multi.choicePermutations P w) h (translate a) := by
  let : MeasurableSpace (Run n) := ⊤
  let : MeasurableSpace (Multi.GameResult n) := ⊤
  refine Eq.trans ?_ (countLawOf_changeDecEq (Subsingleton.elim (modelDecEq P) (parallelDecEq P))
    w h (fun pk ↦ translateProgram (a pk)))
  let x := a (fun u ↦ (h u).pk)
  change ((QuantumRuntime.run₂ _ _ (Model.Quantum.runWithCounts.record P x [] 0)).outcomeMeasure
    ((SubState.basis ()).prod (SubState.basis ()))).map pack = _
  erw [run_translateProgram w h, ← SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    ← QuantumRuntime.run₂_map, translate_record]
  rfl

/-- The joint laws agree on every event at each fixed world and vector of honest keys. -/
theorem run_eq (w : Multi.PermWorld n) (h : Multi.Honest n)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) (E : Set (Multi.GameResult n)) :
    Model.Quantum.runWithCounts P w.1 (fun m : Fin n × Req ↦ (h m.1).sign m.2)
        (a (fun u ↦ (h u).pk)) (pack ⁻¹' E) =
      Multi.countLawOf (Multi.choicePermutations P w) h (translate a) E := by
  let : MeasurableSpace (Multi.GameResult n) := ⊤
  rw [← run_map_eq, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]

end leanSphincs.QuantumGame.ModelBridge
