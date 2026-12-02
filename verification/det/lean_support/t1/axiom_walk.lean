import ABWDetFinal

/-!
Walks the dependency graph of `ABW.theoremDet`, `ABW.brConjecture` and `ABW.brConjecture_abs` and
lists the declarations whose proof term uses `Lean.ofReduceBool` directly (the auxiliary lemmas
that `native_decide` creates), grouped by module.

Run from the workspace root:
  lake env lean ../det/lean_support/t1/axiom_walk.lean   (from the folder lean/)
-/

open Lean Elab Command

/-- All constants reachable from `start` through the constants used by their types and values. -/
partial def reachable (env : Environment) (start : Array Name) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack : Array Name := start
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      for d in ci.getUsedConstantsAsSet do
        if !visited.contains d then stack := stack.push d
  return visited

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in #[``ABW.theoremDet, ``ABW.brConjecture, ``ABW.brConjecture_abs] do
    let deps := reachable env #[root]
    let mut users : Array Name := #[]
    for n in deps.toList do
      if let some ci := env.find? n then
        if ci.getUsedConstantsAsSet.contains ``Lean.ofReduceBool then
          users := users.push n
    -- group by module
    let mut byMod : Std.HashMap Name Nat := {}
    for n in users do
      let m := match env.getModuleIdxFor? n with
        | some idx => env.header.moduleNames[idx.toNat]!
        | none => `current
      byMod := byMod.insert m (byMod.getD m 0 + 1)
    let rows := byMod.toArray.qsort (fun a b => a.1.toString < b.1.toString)
    let lines := rows.map fun (m, c) => s!"  {m}: {c}"
    let dets := rows.foldl (fun s (m, c) => if m.toString.startsWith "ABWDet" then s + c else s) 0
    logInfo m!"{root}: {deps.size} declarations reachable; {users.size} use Lean.ofReduceBool \
      directly ({dets} in ABWDet* modules, {users.size - dets} in the permanent library)\n\
      {String.intercalate "\n" lines.toList}"
