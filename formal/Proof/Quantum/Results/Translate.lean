module

public import Proof.Quantum.Results.Pack
import Proof.Quantum.Games.Direct

/-!
# Counted runs of the multi-user parallel permutation game

Each permutation call uses one parallel layer. Signing calls expose the user and message
as separate port arguments. Packing the result makes the same change to each log entry
and records the length of the log as the total number of signing attempts.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open _root_.Quantum IPFunctor MeasureTheory
open scoped Model.Quantum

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
    {A : QReg} → QComp (Model.Quantum.QuantumPermutationOracles P + Model.Quantum.SigningOracle n Req Spec.Bytes) A B α →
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

private abbrev Program (n P : ℕ) (A : QReg) :=
  QComp (Model.Quantum.QuantumPermutationOracles P + Model.Quantum.SigningOracle n Req Spec.Bytes)
    A UnitRegister (Multi.Forgery n)

private def record {A : QReg} (x : Program n P A) (log : RawLog n) (calls : ℕ) :
    QComp (Multi.taggedSpec n (layerPorts (modelDecEq P))) A UnitRegister (Multi.GameResult n) :=
  countFrom (Multi.charge Multi.direct) (Multi.charge Multi.signing) countLeaf
    (Multi.logSigns (fun _ l t ↦ ⟨l.1, (l.2, t)⟩) (translateProgram x)
      (log.map fun e ↦ (e.1.1, e.1.2, e.2))) (calls, log.length)

private theorem bind_reply {A E : QReg} {α : Type} (e : A ≃ U × E) (answer : Resp)
    (k : Resp → SubInstrument ((U × E) × Unit) (Unit × Unit) α) :
    ((reply e answer).frame Unit).bind k =
      ((SubInstrument.relabel e).frame Unit).bind (fun _ ↦ k answer) := by
  rw [reply, SubInstrument.frame_bind, SubInstrument.bind_assoc,
    SubInstrument.frame_pure, SubInstrument.pure_bind]

variable (p : Spec.Profile) (w : Multi.PermWorld n) (h : Multi.Honest n)
  (sk : Fin n → Spec.SecretKey)
  (hs : ∀ (A : QReg) (u : Fin n) (m : Req),
    (Model.Quantum.permutationRuntime P w.1).run₂ .instruments
      (Model.Quantum.runClassical (B := A) ((Spec.scheme p).sign (sk u) m)) =
        SubInstrument.pure ((h u).sign m))

include hs in
/-- The public game computes the signer on the held register, then restores the caller's
layout. Together these implement exactly one signing port, even on an entangled input. -/
private theorem translate_record {A : QReg} (x : Program n P A) (log : RawLog n) (calls : ℕ) :
    (Model.Quantum.permutationRuntime P w.1).run₂ .instruments
        ((Model.Quantum.runAdversary.go (Spec.scheme p) sk x log calls).map pack) =
      (modelRuntime P w h).run₂ .instruments (record x log calls) := by
  induction x using IFreeM.inductionOn generalizing log calls with
  | pure _ l =>
    rcases l with ⟨rfl, f⟩
    rfl
  | liftBind A c k ih =>
    let R := Model.Quantum.permutationRuntime P w.1
    let T := modelRuntime P w h
    let next (b : _) (l : RawLog n) (d : ℕ) :=
      (Model.Quantum.runAdversary.go (Spec.scheme p) sk (k b) l d).map pack
    rcases c with op | ⟨i | m, E, e⟩
    · refine (R.run₂_primBind .instruments op (fun b ↦ next ⟨b⟩ log calls)).trans ?_
      refine Eq.trans ?_ (T.run₂_primBind .instruments op (fun b ↦ record (k ⟨b⟩) log calls)).symm
      exact congrArg (DSubInstrument.bind _) (funext fun b ↦ ih ⟨b⟩ log calls)
    · refine (R.run₂_queryBind .instruments (.inl i) E e
        (fun b ↦ next ⟨b⟩ log (calls + 1))).trans ?_
      refine Eq.trans ?_ (T.run₂_queryBind .instruments (.direct (fun _ ↦ ())) E e
        (fun b ↦ record (k ⟨b⟩) log (calls + 1))).symm
      exact congrArg (DSubInstrument.bind _) (funext fun b ↦ ih ⟨b⟩ log (calls + 1))
    · let answer := (h m.1).sign m.2
      have step : T.queryStep (.sign m.1 m.2) E e = (reply e answer).frame Unit :=
        sign_step (unitaryOracle (R := layerPorts (modelDecEq P))
          (fun _ ↦ Model.Quantum.permutationOracle P w.1)) (h m.1).sign m.2 E e
      rw [Model.Quantum.runAdversary.go.eq_4, QuantumComp₂.map_eq_bind_pure,
        QuantumComp₂.bind_assoc, QuantumRuntime.run₂_bind, hs, SubInstrument.pure_bind,
        QuantumComp₂.bind_assoc, QuantumRuntime.run₂_act_bind]
      change _ = T.run₂ .instruments (QuantumComp₂.queryBind (.sign m.1 m.2) E e fun b ↦
        countFrom (Multi.charge Multi.direct) (Multi.charge Multi.signing) countLeaf
          (Multi.logSigns (fun _ l t ↦ ⟨l.1, (l.2, t)⟩) (translateProgram (k ⟨b⟩))
            ((log.map fun t ↦ (t.1.1, t.1.2, t.2)) ++ [(m.1, m.2, b)]))
          (calls, log.length + 1))
      erw [T.run₂_queryBind .instruments (.sign m.1 m.2) E e, step, bind_reply]
      refine congrArg (DSubInstrument.bind _) (funext fun _ ↦ ?_)
      have tail := ih ⟨answer⟩ (log ++ [(m, answer)]) calls
      rw [QuantumComp₂.map_eq_bind_pure] at tail
      refine tail.trans ?_
      simp only [record, List.map_append, List.length_append, List.length_singleton]
      rfl

include hs in
/-- The joint laws agree on every event at each fixed permutation and vector of keys. -/
theorem run_eq (a : Model.Quantum.Adversary n P PK Req Spec.Bytes)
    (E : Set (Multi.GameResult n)) :
    letI : MeasurableSpace (Run n) := ⊤
    (Model.Quantum.permutationRuntime P w.1).evalDist₂ .instruments
        (Model.Quantum.runAdversary (Spec.scheme p) sk (a (fun u ↦ (h u).pk)))
        (SubState.basis ()) (pack ⁻¹' E) =
      Multi.countLawOf (Multi.choicePermutations P w) h (translate a) E := by
  let : MeasurableSpace (Run n) := ⊤
  let : MeasurableSpace (Multi.GameResult n) := ⊤
  refine Eq.trans ?_ (congrArg (fun μ : Measure (Multi.GameResult n) ↦ μ E)
    (countLawOf_changeDecEq (Subsingleton.elim (modelDecEq P) (parallelDecEq P))
      w h (fun pk ↦ translateProgram (a pk))))
  let x := a (fun u ↦ (h u).pk)
  have eq := translate_record p w h sk hs x [] 0
  rw [QuantumRuntime.run₂_map] at eq
  have laws := congrArg (fun z : SubInstrument (Unit × Unit) (Unit × Unit) (Multi.GameResult n) ↦
    z.outcomeMeasure ((SubState.basis ()).prod (SubState.basis ())) E) eq
  dsimp only at laws
  erw [SubInstrument.outcomeMeasure_map_eq_map (f := pack) measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top] at laws
  exact laws

end leanSphincs.QuantumGame.ModelBridge
