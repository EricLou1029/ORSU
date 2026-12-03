import LeanChecker
import Lean.Util.FoldConsts

/-! Replay the proof terms of the entire recorded source closure on top of
its external imports. This uses LeanChecker’s kernel replay function while
loading the pinned Mathlib dependency graph only once. -/
open Lean

private def sameGeneratedTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo p, .thmInfo q =>
    p.levelParams == q.levelParams && p.type == q.type && p.value == q.value
  | _, _ => false

private def allowed (name : Name) : Bool :=
  #[`propext, `Classical.choice, `Quot.sound].contains name

/-- Read types and proof/definition bodies, including opaque bodies. -/
private def proofDependencies (base : Environment) (localDecls : Std.HashMap Name ConstantInfo)
    (roots : Array Name) : IO (Nat × Array Name) := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := localDecls[name]? <|> base.checked.get.find? name
      | throw (IO.userError s!"Missing transitive dependency: {name}")
    if ci matches .axiomInfo _ then
      unless allowed name do throw (IO.userError s!"Unexpected transitive axiom: {name}")
      axioms := axioms.insert name
    pending := pending ++ ci.getUsedConstantsAsSet.toArray
  return (seen.size, axioms.toArray.qsort Name.lt)

private unsafe def replayRecordedModules : IO Unit := do
  let path := (← IO.getEnv "PAPER_REPLAY_RECORD").getD "kl-verification.json"
  let record ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let modules : Array String ← IO.ofExcept (record.getObjValAs? (Array String) "modules")
  if modules.isEmpty then throw (IO.userError "No recorded modules")
  let localNames := (modules.map String.toName).toList
  let mut imports : Array Import := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for name in localNames do
    let mFile ← findOLean name
    let mut files := #[mFile]
    let server := OLeanLevel.server.adjustFileName mFile
    if ← server.pathExists then
      files := files.push server
      let privateFile := OLeanLevel.private.adjustFileName mFile
      if ← privateFile.pathExists then files := files.push privateFile
    let parts ← readModuleDataParts files
    let some (header, _) := parts[0]? | throw (IO.userError s!"Missing module data for {name}")
    for imp in header.imports do
      if !localNames.contains imp.module &&
          ([`Paper, `ScalarPrice, `HamSandwich, `PlateauTopology].any (fun prefixName => prefixName.isPrefixOf imp.module)) then
        throw (IO.userError s!"Local olean import missing from source closure: {name} imports {imp.module}")
      if !localNames.contains imp.module && !imports.contains imp then
        imports := imports.push imp
    let some (data, _) := parts.back? | throw (IO.userError s!"Missing declaration data for {name}")
    for decl in data.constNames, ci in data.constants do
      if let some old := constants[decl]? then
        unless sameGeneratedTheorem old ci do
          throw (IO.userError s!"Incompatible duplicate declaration {decl} in {name}")
      constants := constants.insert decl ci
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  for imported in env.header.moduleNames do
    if localNames.contains imported then
      throw (IO.userError s!"Local proof module already in the base environment: {imported}")
  for (name, ci) in constants.toList do
    if let some prior := env.checked.get.find? name then
      unless sameGeneratedTheorem prior ci do
        throw (IO.userError s!"Incompatible declaration in external base: {name}")
  let env' ← (by first | exact env.replay' constants | exact env.replay constants : IO Environment)
  let mut omitted := #[]
  for (name, ci) in constants.toList do
    unless (env'.checked.get.find? name).isSome do
      unless ci.isPartial && !(ci matches .thmInfo _) do
        throw (IO.userError s!"Missing replayed declaration: {name}")
      omitted := omitted.push name.toString
  let mut thms := 0
  let mut matched := 0
  let mut inventory := #[]
  for (name, orig) in constants.toList do
    if orig matches .thmInfo _ then
      thms := thms + 1
      let some restored := env'.checked.get.find? name | throw (IO.userError s!"Missing theorem {name}")
      unless sameGeneratedTheorem orig restored do
        throw (IO.userError s!"Different theorem type or proof {name}")
      matched := matched + 1
      inventory := inventory.push name.toString
  if thms == 0 then throw (IO.userError "Empty theorem inventory")
  IO.println s!"THEOREM_NAMES {(toJson (inventory.qsort (· < ·))).compress}"
  let (reachable, axioms) ← proofDependencies env constants constants.keysArray
  let result := Json.mkObj [
    ("modules", toJson modules.size), ("local_constants", toJson constants.size),
    ("found_after_replay", toJson (constants.size - omitted.size)),
    ("omitted_compiler_partials", toJson (omitted.qsort (· < ·))),
    ("reachable_constants", toJson reachable), ("axioms", toJson (axioms.map Name.toString)),
    ("theorems_total", toJson thms), ("theorem_proofs_and_types_matched",toJson matched)]
  IO.println s!"KL_KERNEL_RESULT {result.compress}"
  env'.freeRegions

#eval replayRecordedModules
