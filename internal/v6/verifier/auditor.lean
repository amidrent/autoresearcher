import Lean.Environment
import Lean.Util.Path
import Lean.Util.InstantiateLevelParams
import Lean.Util.ReplaceExpr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr

open Lean

namespace V6Auditor

/-- Parse a dotted declaration/module name string into a Lean `Name`. -/
def parseName (s : String) : Option Name :=
  if s.isEmpty then
    none
  else
    let parts := s.splitOn "."
    if parts.any String.isEmpty then
      none
    else
      some (parts.foldl (fun acc p => Name.str acc p) Name.anonymous)

/-- Exact structural equality preserving `BinderInfo`, `Level`s, and `MData`,
    ignoring only display names of bound variables (De Bruijn alpha-equivalence). -/
def exprAlphaEq : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .mvar i, .mvar j => i == j
  | .sort u, .sort v => u == v
  | .const n1 us1, .const n2 us2 => n1 == n2 && us1 == us2
  | .app f1 a1, .app f2 a2 => exprAlphaEq f1 f2 && exprAlphaEq a1 a2
  | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 =>
    bi1 == bi2 && exprAlphaEq t1 t2 && exprAlphaEq b1 b2
  | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 =>
    bi1 == bi2 && exprAlphaEq t1 t2 && exprAlphaEq b1 b2
  | .letE _ t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
    nd1 == nd2 && exprAlphaEq t1 t2 && exprAlphaEq v1 v2 && exprAlphaEq b1 b2
  | .lit l1, .lit l2 => l1 == l2
  | .mdata m1 e1, .mdata m2 e2 => m1 == m2 && exprAlphaEq e1 e2
  | .proj s1 i1 e1, .proj s2 i2 e2 => s1 == s2 && i1 == i2 && exprAlphaEq e1 e2
  | _, _ => false

/-- Lean 4.35 emits a partial compiler helper even for total recursive definitions.
    A real `partial def` has an opaque parent, not a safe definition. -/
def isBenignCompilerUnsafeRec (env : Environment) (modIdx : ModuleIdx) (n : Name) : Bool := Id.run do
  let .str parent "_unsafe_rec" := n | return false
  unless env.getModuleIdxFor? parent == some modIdx do return false
  let some (.defnInfo di) := env.find? parent | return false
  let some (.defnInfo hi) := env.find? n | return false
  return di.safety == .safe && hi.safety == .partial &&
    hi.levelParams == di.levelParams && exprAlphaEq hi.type di.type

/-- Peel outer `forallE` binders and return `(binders, returnType)`. -/
def peelForallBindersAux (acc : Array (Name × Expr × BinderInfo)) :
    Expr → Array (Name × Expr × BinderInfo) × Expr
  | .forallE n t b bi => peelForallBindersAux (acc.push (n, t, bi)) b
  | e => (acc, e)

def peelForallBinders (e : Expr) : Array (Name × Expr × BinderInfo) × Expr :=
  peelForallBindersAux #[] e

/-- Check whether `e` is `Prop` or a parameterized predicate returning `Prop`
    after peeling `forallE` binders. -/
def returnsProp (e : Expr) : Bool :=
  (peelForallBinders e).2.isProp

/-- Wrap `body` with `forallE` binders from outermost to innermost. -/
def wrapForall (binders : Array (Name × Expr × BinderInfo)) (body : Expr) : Expr :=
  binders.foldr (fun (n, t, bi) acc => Expr.forallE n t acc bi) body

/-- Build the applied goal `∀ (x₁ : T₁) ... (xₖ : Tₖ), goalName.{lvls} x₁ ... xₖ`. -/
def buildAppliedDefGoal (goalName : Name) (lvls : List Name)
    (binders : Array (Name × Expr × BinderInfo)) : Expr :=
  let k := binders.size
  let head := Expr.const goalName (lvls.map Level.param)
  let args := Array.ofFn (n := k) fun i => Expr.bvar (k - 1 - i.val)
  wrapForall binders (mkAppN head args)

/-- Peel up to `n` leading `lam` binders from `e`. -/
def peelLamsAux (acc : Array (Name × Expr × BinderInfo)) :
    Nat → Expr → Array (Name × Expr × BinderInfo) × Expr
  | 0, e => (acc, e)
  | n + 1, .lam nm t b bi => peelLamsAux (acc.push (nm, t, bi)) n b
  | _ + 1, e => (acc, e)

/-- Build the unfolded `Prop` type for a (possibly parameterized) `def` goal.
    For `def g (x : T) : Prop := P x`, converts leading `lam` binders of `d.value`
    into `forallE` binders; if `d.value` is eta-contracted (`def g : T → Prop := P`),
    applies the remaining `forallE` parameters cleanly. -/
def buildUnfoldedDefGoal (dType dValue : Expr) : Expr :=
  let (typeBinders, _) := peelForallBinders dType
  let k := typeBinders.size
  let (lamBinders, remVal) := peelLamsAux #[] k dValue
  let peeled := lamBinders.size
  if peeled == k then
    wrapForall lamBinders remVal
  else
    let remCount := k - peeled
    let remBinders := typeBinders.extract peeled k
    let lifted := remVal.liftLooseBVars 0 remCount
    let remArgs := Array.ofFn (n := remCount) fun i => Expr.bvar (remCount - 1 - i.val)
    let applied := mkAppN lifted remArgs
    wrapForall (lamBinders ++ remBinders) applied

structure GoalInfo where
  name        : Name
  levelParams : List Name
  unfolded    : Expr
  applied?    : Option Expr
  deriving Inhabited

def extractGoal (env : Environment) (n : Name) : Option GoalInfo :=
  match env.find? n with
  | some (.defnInfo d) =>
    if returnsProp d.type then
      let (binders, _) := peelForallBinders d.type
      let unfolded := buildUnfoldedDefGoal d.type d.value
      let applied := buildAppliedDefGoal n d.levelParams binders
      some { name := n, levelParams := d.levelParams, unfolded, applied? := some applied }
    else
      none
  | some (.thmInfo t) =>
    some { name := n, levelParams := t.levelParams, unfolded := t.type, applied? := none }
  | _ => none

/-- Memoized direct kernel axiom collector.
    Walks `env.find?` directly without trusting serialized `exportedAxiomsExt` state. -/
structure AxiomState where
  seen   : NameMap (Array Name) := {}
  axioms : NameSet := {}

abbrev AxiomM := ReaderT Environment (StateM AxiomState)

partial def collectAxiomsAux (c : Name) : AxiomM Unit := do
  let s ← get
  if let some axs := s.seen.find? c then
    modify fun st => { st with axioms := axs.foldl (init := st.axioms) fun acc a => acc.insert a }
    return
  let savedAxioms := s.axioms
  modify fun st => { st with axioms := {}, seen := st.seen.insert c #[] }
  let env ← read
  let visitExpr (e : Expr) : AxiomM Unit :=
    e.getUsedConstants.forM collectAxiomsAux
  match env.find? c with
  | some (.axiomInfo v) =>
    modify fun st => { st with axioms := st.axioms.insert c }
    visitExpr v.type
  | some (.defnInfo v) =>
    visitExpr v.type
    visitExpr v.value
  | some (.thmInfo v) =>
    visitExpr v.type
    visitExpr v.value
  | some (.opaqueInfo v) =>
    visitExpr v.type
    visitExpr v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => visitExpr v.type
  | some (.recInfo v) => visitExpr v.type
  | some (.inductInfo v) =>
    visitExpr v.type
    v.ctors.forM collectAxiomsAux
  | none => pure ()
  let collected := (← get).axioms
  let sorted := collected.toArray.qsort Name.lt
  modify fun st => {
    seen   := st.seen.insert c sorted
    axioms := sorted.foldl (init := savedAxioms) fun acc a => acc.insert a
  }

def collectAxiomsFor (env : Environment) (cache : AxiomState) (c : Name) :
    Array Name × AxiomState :=
  let m : AxiomM Unit := do
    modify fun s => { s with axioms := {} }
    collectAxiomsAux c
  let ((), st) := m.run env |>.run cache
  let axs := st.seen.find? c |>.getD #[]
  (axs, { st with axioms := {} })

structure CliArgs where
  target        : String := ""
  challengeDecl : String := ""
  solutionMods  : Array String := #[]
  leanPath      : String := ""
  sysroot       : String := ""
  helperMode    : Bool := false
  decl          : String := ""
  expectedTypeFile : String := ""

def parseCliArgs (args : List String) : Except String CliArgs :=
  go args ({} : CliArgs)
where
  go : List String → CliArgs → Except String CliArgs
    | [], acc => .ok acc
    | "--target" :: v :: rest, acc => go rest { acc with target := v }
    | "--helper-mode" :: rest, acc => go rest { acc with helperMode := true }
    | "--decl" :: v :: rest, acc => go rest { acc with decl := v }
    | "--expected-type-file" :: v :: rest, acc => go rest { acc with expectedTypeFile := v }
    | "--challenge-decl" :: v :: rest, acc => go rest { acc with challengeDecl := v }
    | "--solution-mods" :: v :: rest, acc =>
      let mods := (v.splitOn ",").filter (fun s => !s.isEmpty) |>.toArray
      go rest { acc with solutionMods := mods }
    | "--lean-path" :: v :: rest, acc => go rest { acc with leanPath := v }
    | "--sysroot" :: v :: rest, acc => go rest { acc with sysroot := v }
    | flag :: _, _ => .error s!"unexpected argument: {flag}"

def reject (code detail : String) : IO UInt32 := do
  IO.println s!"V6_REJECT:{code}:{detail}"
  return 1

def matchesExact (n : Name) (s : String) : Bool :=
  n.toString == s

def matchesSuffix (n : Name) (suffix : String) : Bool :=
  let s := n.toString
  s == suffix || s.endsWith ("." ++ suffix)

/-- Check whole name components, including any nested auxiliary proofs. -/
private def isOwnedAuxProof (owner : Name) : Name → Bool
  | .str parent part =>
    match part.dropPrefix? "_proof_" with
    | some digits => !digits.isEmpty && digits.all Char.isDigit &&
        (parent == owner || isOwnedAuxProof owner parent)
    | none => false
  | _ => false

/-- Lean hoists proofs such as `Nat.AtLeastTwo 2` under the enclosing declaration.
    Expand one layer per pass, never unfolding ordinary constants or imports. -/
private def inlineLocalAuxProofs (owner : Name) (findLocal : Name → Option ConstantInfo)
    (e : Expr) : Option Expr :=
  go 16 e
where
  auxProof? (n : Name) : Option TheoremVal := do
    guard (isOwnedAuxProof owner n)
    let some (.thmInfo t) := findLocal n | none
    return t
  go (fuel : Nat) (expr : Expr) : Option Expr := do
    unless expr.getUsedConstants.any (fun n => (auxProof? n).isSome) do return expr
    let fuel + 1 := fuel | none
    let expanded := expr.replace fun sub => do
      let .const n ls := sub | none
      let t ← auxProof? n
      return t.value.instantiateLevelParams t.levelParams ls
    go fuel expanded

/-- The controller compiles the stub separately, without Solution on LEAN_PATH.
    Read its isolated data directly, never resolving the obligation in the candidate's
    environment. The compiler input embeds the exact source to prevent stale pairings. -/
def helperGoal (file : System.FilePath) : IO (Option GoalInfo) := do
  let src ← IO.FS.readFile file
  let (data, _) ← Lean.readModuleData (file.withExtension "olean")
  let some (.defnInfo marker) := data.constants.find? (·.name == `V6ExpectedSource) | return none
  unless marker.value == mkStrLit src do return none
  let some (.defnInfo d) := data.constants.find? (·.name == `V6Expected) | return none
  unless returnsProp d.type do return none
  let some unfolded := inlineLocalAuxProofs d.name (fun n => data.constants.find? (·.name == n))
      (buildUnfoldedDefGoal d.type d.value) | return none
  -- A stub-local constant could have the same name but a different meaning
  -- in Solution. Only constants from shared imports may occur in the type.
  for n in unfolded.getUsedConstants do
    if data.constNames.contains n then return none
  return some { name := d.name, levelParams := d.levelParams, unfolded, applied? := none }

def runAudit (cli : CliArgs) : IO UInt32 := do
  let cli := if cli.helperMode && cli.solutionMods.isEmpty then
      { cli with solutionMods := #[String.intercalate "." ((cli.decl.splitOn ".").take 3)] }
    else cli
  if cli.helperMode then
    unless cli.target.isEmpty && cli.challengeDecl.isEmpty && !cli.decl.isEmpty &&
        cli.expectedTypeFile.endsWith ".lean" && cli.solutionMods.size == 1 do
      return ← reject "COMPILE_ERROR" "bad_helper_args"
    let mod := cli.solutionMods[0]!
    unless mod.startsWith "Solution.Vault." && (mod.splitOn ".").length == 3 &&
        cli.decl.startsWith (mod ++ ".") do
      return ← reject "STATEMENT_DRIFT" "invalid_helper_origin"
  else if cli.target.isEmpty || !cli.decl.isEmpty || !cli.expectedTypeFile.isEmpty then
    return ← reject "COMPILE_ERROR" "missing_target_arg"
  if cli.solutionMods.isEmpty then
    return ← reject "COMPILE_ERROR" "missing_solution_mods_arg"

  let mut solModNames : Array Name := #[]
  for ms in cli.solutionMods do
    match parseName ms with
    | some mn =>
      if mn == `Challenge then
        return ← reject "FORBIDDEN_CONSTRUCT" "solution_shadows_challenge"
      solModNames := solModNames.push mn
    | none =>
      return ← reject "COMPILE_ERROR" s!"invalid_solution_module_name:{ms}"

  let sysroot : System.FilePath ←
    if !cli.sysroot.isEmpty then
      pure (System.FilePath.mk cli.sysroot)
    else
      Lean.findSysroot
  let sp := System.SearchPath.parse cli.leanPath
  Lean.initSearchPath sysroot sp

  let mut imports : Array Import := #[{ module := `Challenge }]
  for mn in solModNames do
    imports := imports.push { module := mn }

  -- Pure-data olean import: ZERO plugins, ZERO environment extension initializers,
  -- ZERO untrusted macros/syntax/elaborators executed.
  let env ← Lean.importModules imports {} (plugins := #[]) (leakEnv := false) (loadExts := false)

  let some challengeIdx := env.getModuleIdx? `Challenge |
    return ← reject "COMPILE_ERROR" "missing_challenge_module"

  let mut solIdxs : Array ModuleIdx := #[]
  for mn in solModNames do
    match env.getModuleIdx? mn with
    | some idx => solIdxs := solIdxs.push idx
    | none => return ← reject "COMPILE_ERROR" s!"missing_solution_module:{mn}"

  -- 1. Locate immutable target specification strictly inside Challenge.
  let challengeConsts := env.header.moduleData[challengeIdx.toNat]!.constNames
  let mut allChallengeGoals : Array GoalInfo := #[]
  for n in challengeConsts do
    if !n.isInternal then
      if let some g := extractGoal env n then
        allChallengeGoals := allChallengeGoals.push g

  let targetReq := if cli.helperMode then cli.decl else cli.target
  let challengeDeclReq := cli.challengeDecl
  let isQualified : Bool := targetReq.contains '.'

  let mut matchedGoals : Array GoalInfo := #[]
  if cli.helperMode then
    let some expected ← helperGoal cli.expectedTypeFile |
      return ← reject "STATEMENT_DRIFT" "invalid_expected_obligation"
    matchedGoals := matchedGoals.push expected
  else if challengeDeclReq != "" then
    let chalIsQualified : Bool := challengeDeclReq.contains '.'
    for item in allChallengeGoals do
      let n := item.name
      if matchesExact n challengeDeclReq || (!chalIsQualified && matchesExact n ("Challenge." ++ challengeDeclReq)) then
        matchedGoals := matchedGoals.push item
    if matchedGoals.size > 1 then
      return ← reject "STATEMENT_DRIFT" s!"ambiguous_challenge_target:{challengeDeclReq}"
    if matchedGoals.size == 0 then
      return ← reject "STATEMENT_DRIFT" s!"missing_explicit_goal_binding:{challengeDeclReq}"
  else
    for item in allChallengeGoals do
      let n := item.name
      if matchesExact n targetReq || matchesExact n ("Challenge." ++ targetReq) then
        matchedGoals := matchedGoals.push item
    if matchedGoals.size > 1 then
      return ← reject "STATEMENT_DRIFT" s!"ambiguous_challenge_target:{targetReq}"
    if matchedGoals.size == 0 then
      return ← reject "STATEMENT_DRIFT" s!"missing_explicit_goal_binding:{targetReq}"

  let goal := matchedGoals[0]!

  -- 2. Locate unique proof theorem strictly inside Solution modules.
  let mut exactProofs : Array Name := #[]
  let mut scopedProofs : Array Name := #[]
  let mut suffixProofs : Array Name := #[]
  for idx in solIdxs do
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if !n.isInternal then
        if let some (.thmInfo _) := env.find? n then
          let s := n.toString
          if s == targetReq then
            exactProofs := exactProofs.push n
          if !isQualified then
            if matchesSuffix n targetReq then
              suffixProofs := suffixProofs.push n
            if s == targetReq || (s.startsWith "Solution." && s.endsWith ("." ++ targetReq)) then
              scopedProofs := scopedProofs.push n

  let proofName : Name ←
    if isQualified then
      if exactProofs.size == 0 then
        return ← reject "STATEMENT_DRIFT" s!"missing_proof_theorem_in_solution:{targetReq}"
      if exactProofs.size > 1 then
        return ← reject "STATEMENT_DRIFT" s!"ambiguous_proof_theorem_in_solution:{targetReq}"
      pure exactProofs[0]!
    else
      if suffixProofs.size > 1 then
        return ← reject "STATEMENT_DRIFT" s!"ambiguous_proof_suffix_collision:{targetReq}"
      if scopedProofs.size == 0 then
        if suffixProofs.size > 0 then
          return ← reject "STATEMENT_DRIFT" s!"proof_namespace_mismatch:{suffixProofs[0]!}"
        return ← reject "STATEMENT_DRIFT" s!"missing_proof_theorem_in_solution:{targetReq}"
      if scopedProofs.size > 1 then
        return ← reject "STATEMENT_DRIFT" s!"ambiguous_proof_theorem_in_solution:{targetReq}"
      pure scopedProofs[0]!

  let some proofModIdx := env.getModuleIdxFor? proofName |
    return ← reject "STATEMENT_DRIFT" s!"unknown_proof_origin:{proofName}"
  if proofModIdx == challengeIdx || !solIdxs.contains proofModIdx then
    return ← reject "STATEMENT_DRIFT" s!"wrong_declaration_origin:{proofName}"
  let some (.thmInfo proofInfo) := env.find? proofName |
    return ← reject "STATEMENT_DRIFT" s!"declaration_not_theorem:{proofName}"

  -- 3. Exact SafeVerify / Comparator theorem signature check (including parameterized def goals).
  let mut proofType := proofInfo.type
  if cli.helperMode then
    let findLocal := fun n => if env.getModuleIdxFor? n == some proofModIdx then env.find? n else none
    let some expanded := inlineLocalAuxProofs proofName findLocal proofType |
      return ← reject "STATEMENT_DRIFT" s!"type_or_level_mismatch:{proofName}"
    proofType := expanded
  let typeMatches :=
    exprAlphaEq proofType goal.unfolded ||
    (match goal.applied? with
     | some appGoal => exprAlphaEq proofInfo.type appGoal
     | none => false)
  let exactMatch := proofInfo.levelParams == goal.levelParams && typeMatches
  unless exactMatch do
    return ← reject "STATEMENT_DRIFT" s!"type_or_level_mismatch:{proofName}"

  -- 4. Local module audit for axioms, unsafe, partial, extern, implemented_by.
  let allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let allLocalMods : Array ModuleIdx := #[challengeIdx] ++ solIdxs
  let mut worklist : Array Name := #[proofName]
  let mut axCache : AxiomState := {}

  for idx in allLocalMods do
    for n in env.header.moduleData[idx.toNat]!.constNames do
      -- A self-contained Vault module cannot introduce another module's public names.
      if cli.helperMode && idx != challengeIdx && !isPrivateName n &&
          !solModNames[0]!.isPrefixOf n then
        return ← reject "FORBIDDEN_CONSTRUCT" s!"outside_helper_namespace:{n}"
      -- Compiler helpers are not closure roots. Step 5 still rejects any reachable helper.
      let benignHelper := isBenignCompilerUnsafeRec env idx n
      if !benignHelper then
        worklist := worklist.push n
        if n.toString.endsWith "._unsafe_rec" then
          return ← reject "FORBIDDEN_CONSTRUCT" s!"partial_unsafe_rec:{n}"
      match env.find? n with
      | some (.axiomInfo _) =>
        return ← reject "UNAPPROVED_AXIOM" s!"local_axiom:{n}"
      | some ci =>
        if ci.isUnsafe then
          return ← reject "FORBIDDEN_CONSTRUCT" s!"unsafe:{n}"
        if !benignHelper && ci.isPartial then
          return ← reject "FORBIDDEN_CONSTRUCT" s!"partial:{n}"
      | none => pure ()
      if Lean.isExtern env n then
        return ← reject "FORBIDDEN_CONSTRUCT" s!"extern:{n}"
      if (Lean.Compiler.getImplementedBy? env n).isSome then
        return ← reject "FORBIDDEN_CONSTRUCT" s!"implemented_by:{n}"
      let (axs, nextCache) := collectAxiomsFor env axCache n
      axCache := nextCache
      for a in axs do
        if a == ``sorryAx then
          return ← reject "SORRY_DETECTED" s!"sorryAx_in:{n}"
        if a == `Lean.ofReduceBool || a == `Lean.trustCompiler then
          return ← reject "FORBIDDEN_CONSTRUCT" s!"native_decide_axiom:{a}:in:{n}"
        unless allowedAxioms.contains a do
          return ← reject "UNAPPROVED_AXIOM" s!"{a}:in:{n}"

  -- 5. Transitive constant-closure audit with allowOpaque := true (SEC-14).
  let mut visited : NameSet := {}
  while !worklist.isEmpty do
    let cur := worklist.back!
    worklist := worklist.pop
    if visited.contains cur then
      continue
    visited := visited.insert cur
    let cs := cur.toString
    if cur == ``sorryAx then
      return ← reject "SORRY_DETECTED" s!"transitive_sorryAx:{cur}"
    if cur == `Lean.ofReduceBool || cur == `Lean.trustCompiler then
      return ← reject "FORBIDDEN_CONSTRUCT" s!"transitive_compiler_trust:{cur}"
    if cs.endsWith "._unsafe_rec" || cur == `Lean.Order.fix || cur == `Lean.Order.lfp_monotone then
      return ← reject "FORBIDDEN_CONSTRUCT" s!"transitive_partial:{cur}"
    if let some ci := env.find? cur then
      if ci.isUnsafe then
        return ← reject "FORBIDDEN_CONSTRUCT" s!"transitive_unsafe:{cur}"
      if ci.isPartial then
        return ← reject "FORBIDDEN_CONSTRUCT" s!"transitive_partial:{cur}"
      for dep in ci.type.getUsedConstants do
        if !visited.contains dep then
          worklist := worklist.push dep
      if let some val := ci.value? true then
        for dep in val.getUsedConstants do
          if !visited.contains dep then
            worklist := worklist.push dep

  let (targetAxioms, _) := collectAxiomsFor env axCache proofName
  for a in targetAxioms do
    if a == ``sorryAx then
      return ← reject "SORRY_DETECTED" s!"sorryAx_in_target:{proofName}"
    if a == `Lean.ofReduceBool || a == `Lean.trustCompiler then
      return ← reject "FORBIDDEN_CONSTRUCT" s!"native_decide_in_target:{a}"
    unless allowedAxioms.contains a do
      return ← reject "UNAPPROVED_AXIOM" s!"{a}:in_target:{proofName}"

  let axList := String.intercalate "," (targetAxioms.toList.map Name.toString)
  if cli.helperMode then
    IO.println s!"V6_HELPER_AUDIT_OK|decl={proofName}|axioms={axList}"
  else
    IO.println s!"V6_AUDIT_OK|proof={proofName}|goal={goal.name}|axioms={axList}"
  return 0

end V6Auditor

def main (args : List String) : IO UInt32 := do
  match V6Auditor.parseCliArgs args with
  | .error msg =>
    IO.println s!"V6_REJECT:COMPILE_ERROR:bad_auditor_args:{msg}"
    return 1
  | .ok cli =>
    V6Auditor.runAudit cli
