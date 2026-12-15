import leanSphincs

/-!
A check: this file adds no axiom. It fails to build if a headline theorem, or any declaration of any
module of the library (`Model.…`, `Scheme.…`, `Statements.…`, `Proof.…` and `leanSphincs`), depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of
`sorry` or the `Lean.ofReduceBool` of `native_decide`.
-/

/-- info: 'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityStandardUsers

/-- info: 'leanSphincs.unforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/-- info: 'leanSphincs.fixedCostsStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsStandardUsers

/-- info: 'leanSphincs.fixedCostsAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsAutomatedUsers

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.correctness

/-- info: 'leanSphincs.signingCostStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostStandardUsers

/-- info: 'leanSphincs.signingCostAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostAutomatedUsers

/-- info: 'leanSphincs.randomPermutationModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv

/-- info: 'leanSphincs.randomPermutationModelEquiv_prEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv_prEvent

/-- info: 'leanSphincs.seedRecoveryStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryStandardUsers

/-- info: 'leanSphincs.seedRecoveryAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryAutomatedUsers

/-- info: 'leanSphincs.qrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityStandard

/-- info: 'leanSphincs.qrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.multiUserQrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserQrpmUnforgeabilityStandard

/-- info: 'leanSphincs.multiUserQrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserQrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.QuantumGame.ModelBridge.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.ModelBridge.run_eq

/-- info: 'leanSphincs.QuantumGame.ModelBridge.test_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.ModelBridge.test_iff

/-- info: 'leanSphincs.QuantumGame.ModelBridge.fixed_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.ModelBridge.fixed_win

/-- info: 'leanSphincs.QuantumGame.ModelBridge.seeds_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.ModelBridge.seeds_mass

/-- info: 'leanSphincs.QuantumGame.ModelBridge.advantage_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.ModelBridge.advantage_eq

/-- info: 'leanSphincs.QuantumGame.ModelBridge.advantage_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.QuantumGame.ModelBridge.advantage_one

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `leanSphincs || [`Model, `Scheme, `Statements, `Proof].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"

/-!
## Statement closure

All four public theorems quantify over the game of `Model.Quantum` applied to `Spec.scheme`.
Follow their types and definition bodies, but never theorem proofs. Every library reference
must belong to `Model` or `Scheme`, even when it names another theorem. Neither module family
may import other library code. Only the proofs may use all-path charge predicates.
-/

namespace ClosureAudit

open Lean

/-- Roots of the modules of the library. Every other module is external. -/
def libraryRoots : List Name :=
  [`Model, `Scheme, `Statements, `Proof, `Tests, `leanSphincs, `StatementsCheck, `AxiomsCheck]

/-- Statement modules with the theorems each must contain, and the boundary of their closure. -/
structure Config where
  statements : Array (Name × Array Name)
  /-- The module prefixes that may own a definition reachable from a statement. -/
  owners : Array Name := #[`Model, `Scheme]
  /-- For each definition module prefix, the prefixes of the library modules it may import,
  directly or not. -/
  imports : Array (Name × Array Name) := #[
    (`Model, #[`Model, `Scheme]),
    (`Scheme, #[`Model, `Scheme])]
  /-- The charge predicates, on which no statement may depend. -/
  forbidden : Array Name :=
    #[``leanSphincs.QuantumGame.Bounded, ``leanSphincs.QuantumGame.Parallel.Bounded,
      ``leanSphincs.QuantumGame.Multi.Bounded, ``IPFunctor.IFreeM.IsChargeBound]

def isLibrary (m : Name) : Bool := libraryRoots.contains m.getRoot

def Config.isOwner (cfg : Config) (m : Name) : Bool := cfg.owners.any (·.isPrefixOf m)

/-- The imported module defining `n`. -/
def ownerOf? (env : Environment) (n : Name) : Option Name := do
  env.header.moduleNames[(← env.getModuleIdxFor? n)]?

def arrow (names : List String) : String := " → ".intercalate names

/-- For each imported module, a chain of imports from it to a module satisfying `bad`. -/
def importChains (env : Environment) (bad : Name → Bool) : CoreM (Array (Option (List Name))) := do
  let names := env.header.moduleNames
  let mut chains : Array (Option (List Name)) := #[]
  for i in [0:names.size] do
    let mut chain := none
    for imp in env.header.moduleData[i]!.imports do
      let some j := env.getModuleIdx? imp.module | throwError "{imp.module} is not loaded"
      unless j.toNat < i do throwError "{names[i]!} precedes its import {imp.module}"
      if chain.isNone then
        if bad imp.module then chain := some [names[i]!, imp.module]
        else if let some c := chains[j.toNat]! then chain := some (names[i]! :: c)
    chains := chains.push chain
  return chains

/-- Collects the constants, and the structures of projections, occurring in an expression. -/
partial def collect (e : Expr) : StateM (Std.HashSet Expr × NameSet) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, ns) => (seen.insert e, ns)
  match e with
  | .const n _ => modify fun (seen, ns) => (seen, ns.insert n)
  | .proj s _ b => modify (fun (seen, ns) => (seen, ns.insert s)); collect b
  | .app f a => collect f; collect a
  | .lam _ t b _ | .forallE _ t b _ => collect t; collect b
  | .letE _ t v b _ => collect t; collect v; collect b
  | .mdata _ b => collect b
  | _ => pure ()

/-- What a constant depends on: its type and the data of a definition, never a proof. -/
def references (c : ConstantInfo) : Array Name :=
  let (exprs, names) : Array Expr × List Name := match c with
    | .defnInfo v => (#[v.type, v.value], v.all)
    | .opaqueInfo v => (#[v.type, v.value], v.all)
    | .inductInfo v => (#[v.type], v.all ++ v.ctors)
    | .ctorInfo v => (#[v.type], [v.induct])
    | .recInfo v => (#[v.type] ++ v.rules.toArray.map (·.rhs), v.all)
    | c => (#[c.type], [])
  (exprs.forM collect |>.run ({}, names.foldl NameSet.insert {})).2.2.toArray

/-- References in types and definition data have no exemption for statement modules. -/
def refViolation (cfg : Config) (env : Environment) (external : Array (Option (List Name)))
    (n : Name) : Option String := Id.run do
  if cfg.forbidden.contains n then return some "charge predicate"
  let some c := env.find? n | return some "unknown constant"
  let some i := env.getModuleIdxFor? n | return some "not owned by an imported module"
  let o := env.header.moduleNames[i]!
  if !isLibrary o then
    return external[i.toNat]!.map fun chain =>
      s!"external module importing the library: {arrow (chain.map toString)}"
  if o.getRoot == `Proof then return some "owned by a Proof module"
  unless cfg.isOwner o do return some s!"declaration outside {cfg.owners.toList}"
  if let .axiomInfo _ := c then return some "declaration without a body"
  return none

/-- The chain of `parent` links ending at `n`. -/
partial def ancestry (parent : NameMap Name) (n : Name) (acc : List Name := []) : List Name :=
  match parent.find? n with
  | some p => ancestry parent p (n :: acc)
  | none => n :: acc

/-- The chain of constants from an audited theorem to `n`, with their modules. -/
def pathTo (env : Environment) (parent : NameMap Name) (n : Name) : String :=
  arrow <| (ancestry parent n).map fun n => s!"{n} [{(ownerOf? env n).getD `none}]"

/-- Fails unless the statements are closed; returns the numbers of audited theorems and of
reachable constants. -/
def audit (cfg : Config) : CoreM (Nat × Nat) := do
  let env ← getEnv
  unless !env.header.isModule && env.header.modules.all (·.importAll) do
    throwError "the closure audit needs every imported declaration: run it outside the module system"
  let names := env.header.moduleNames
  let mut errors : Array String := #[]
  let external ← importChains env isLibrary
  for (scope, allowed) in cfg.imports do
    let outside ← importChains env fun m => isLibrary m && !allowed.any (·.isPrefixOf m)
    for i in [0:names.size] do
      if scope.isPrefixOf names[i]! then
        if let some c := outside[i]! then
          errors := errors.push s!"{arrow (c.map toString)}: imported outside {allowed.toList}"
  let mut roots : Array Name := #[]
  for (m, inventory) in cfg.statements do
    let some i := env.getModuleIdx? m
      | errors := errors.push s!"{m}: statement module not imported"; continue
    for imp in env.header.moduleData[i]!.imports do
      if imp.isExported && isLibrary imp.module && !cfg.isOwner imp.module then
        errors := errors.push s!"{m}: public import of {imp.module} outside {cfg.owners.toList}"
    let mut listed : NameSet := {}
    for n in inventory do
      if listed.contains n then errors := errors.push s!"{n}: listed twice for {m}"
      listed := listed.insert n
      match env.find? n, ownerOf? env n with
      | some (.thmInfo _), some o =>
        unless o == m do errors := errors.push s!"{n} [{o}]: required in {m}"
      | some _, _ => errors := errors.push s!"{n}: required theorem of {m} is not a theorem"
      | none, _ => errors := errors.push s!"{n}: required theorem missing from {m}"
    let start := roots.size
    for n in env.header.moduleData[i]!.constNames do
      unless Lean.isPrivateName n || listed.contains n do
        errors := errors.push s!"{m}: unlisted public declaration {n}"
      if let some (.thmInfo _) := env.find? n then roots := roots.push n
    if roots.size == start then errors := errors.push s!"{m}: no theorems"
  -- The inventory checks root kinds and owners. A root used by another type is a reference too.
  let mut parent : NameMap Name := {}
  let mut seen : NameSet := {}
  let mut queue : Array Name := #[]
  for n in roots do
    seen := seen.insert n
    queue := queue.push n
  let mut head := 0
  while h : head < queue.size do
    let n := queue[head]
    head := head + 1
    let some c := env.find? n | continue
    unless (env.getModuleIdxFor? n).any (isLibrary names[·]!) do continue
    for r in references c do
      if let some why := refViolation cfg env external r then
        let owner := (ownerOf? env r).getD `none
        errors := errors.push s!"{pathTo env parent n} → {r} [{owner}]: {why}"
        continue
      if seen.contains r then continue
      seen := seen.insert r
      parent := parent.insert r n
      queue := queue.push r
  unless errors.isEmpty do
    throwError "statement closure: {errors.size} violations\n{"\n".intercalate errors.toList}"
  return (roots.size, queue.size)

/-- The complete public surface of the quantum statement module. -/
def statements : Config where
  statements := #[
    (`Statements.QuantumSecurity, #[``leanSphincs.qrpmUnforgeabilityStandard,
      ``leanSphincs.qrpmUnforgeabilityAutomated,
      ``leanSphincs.multiUserQrpmUnforgeabilityStandard,
      ``leanSphincs.multiUserQrpmUnforgeabilityAutomated])]

end ClosureAudit

run_cmd discard <| Lean.Elab.Command.liftCoreM (ClosureAudit.audit ClosureAudit.statements)
