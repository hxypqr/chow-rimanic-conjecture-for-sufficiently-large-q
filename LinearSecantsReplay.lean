import Lean.CoreM
import Lean.Replay

/-!
Replay every safe, total local declaration into a separate environment importing only Mathlib.
Run with `lake env lean --run LinearSecantsReplay.lean` after the build.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `FunctionFieldLRC.LinearSecants}] {}
  let base ← importModules #[{module := `Mathlib}] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut support := 0
  let mut thms := 0
  let mut duplicates := 0
  let mut mods := 0
  for mod in src.header.moduleNames, data in src.header.moduleData do
    if (`FunctionFieldLRC).isPrefixOf mod then
      mods := mods + 1
      for ci in data.constants do
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Local axiom {ci.name}"
        if ci.isUnsafe || ci.isPartial then
          if ci.isTheorem then
            throw <| IO.userError s!"Uncheckable theorem {ci.name}"
          IO.println s!"Excluded from proof replay (compiler support) {ci.name}"
          support := support + 1
          continue
        if (base.toKernelEnv.find? ci.name).isSome then
          throw <| IO.userError s!"Already present in Mathlib {ci.name}"
        if let some prev := decls[ci.name]? then
          if !prev.isTheorem || !ci.isTheorem || prev.type != ci.type || prev.value? != ci.value? then
            throw <| IO.userError s!"Conflicting declaration {ci.name}"
          duplicates := duplicates + 1
        if ci.isTheorem then thms := thms + 1
        decls := decls.insert ci.name ci
  let checked ← base.replay decls
  for (name, _) in decls do
    unless (checked.toKernelEnv.find? name).isSome do
      throw <| IO.userError s!"Missing after replay {name}"
  for name in [`function_field_real_slope, `explicitSlope_pos, `exact_linear_slope,
      `sharp_laurent_threshold, `short_lines_epsilon, `uniform_descent] do
    let n := `FunctionFieldLRC.Quadratic.LinearRange ++ name
    unless decls.contains n do
      throw <| IO.userError s!"Missing endpoint {n}"
  IO.println s!"Excluded {support} unsafe or partial implementation declarations."
  IO.println s!"Found {duplicates} repeated identical declarations."
  IO.println s!"Passed. Replayed {decls.size} distinct declarations with {thms - duplicates} theorems across {mods} modules over Mathlib."
