module

public import Lean

public section
open Lean

def forbidden (n : Name) : Bool :=
  (`MO202487).isPrefixOf n || n == `sorryAx || n == `Lean.ofReduceBool ||
  n == `Tame.universal_certificate || n == `Tame.universal_intrexagon ||
  n == `Tame.tame_intrexagon

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for m in mods do
    let path ← findOLean m
    let parts ← readModuleDataParts #[path, path.withExtension "olean.server", path.withExtension "olean.private"]
    for (data, _) in parts do
      for i in data.imports do
        unless mods.contains i.module || i.module == `Init || (`Mathlib).isPrefixOf i.module do
          throw (IO.userError s!"unexpected external import {i.module}")
      for c in data.constants do
        constants := constants.insert c.name c
  -- Public module signatures may omit bodies; audit the merged private data.
  for (_, c) in constants do
    if let .axiomInfo _ := c then throw (IO.userError s!"local axiom {c.name}")
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"unsafe/partial {c.name}")
    if forbidden c.name then throw (IO.userError s!"forbidden declaration {c.name}")
    if c.type.hasSorry then throw (IO.userError s!"placeholder in type {c.name}")
    for dep in c.type.getUsedConstants do
      if forbidden dep then throw (IO.userError s!"forbidden type dependency {c.name}: {dep}")
    if let some e := c.value? true then
      if e.hasSorry then throw (IO.userError s!"placeholder in body {c.name}")
      for dep in e.getUsedConstants do
        if forbidden dep then throw (IO.userError s!"forbidden proof dependency {c.name}: {dep}")
  IO.println s!"PASS: all {constants.size} local declarations checked, including opaque theorem bodies; no placeholders, local axioms, unsafe declarations, old MO202487 dependency, or Intrexagon implementation/certificate."
  for root in [`IndependentIntrexagon.Direct.obstruction, `IndependentIntrexagon.fary_milnor, `IndependentIntrexagon.second_hull,
      `IndependentIntrexagon.second_hull_contacts, `IndependentIntrexagon.milnor_six, `IndependentIntrexagon.second_hull_segment,
      `IndependentIntrexagon.crookedness, `IndependentIntrexagon.four_sections, `IndependentIntrexagon.open_six, `IndependentIntrexagon.superbridge_lower] do
    let mut queue : Array (Name × List Name) := #[(root, [root])]
    let mut seen : Std.HashSet Name := {}
    let mut idx := 0
    let mut found : Option (List Name) := none
    while idx < queue.size && found.isNone do
      let (n, path) := queue[idx]!
      idx := idx + 1
      if n == `IndependentWeave.twisted then
        found := some path
      else if !seen.contains n then
        seen := seen.insert n
        if let some c := constants[n]? then
          let deps := c.type.getUsedConstants ++
            ((c.value? true).map Expr.getUsedConstants |>.getD #[])
          for dep in deps do
            if constants.contains dep then
              queue := queue.push (dep, path ++ [dep])
    match found with
    | some path => IO.println s!"{root}: {path}"
    | none => throw (IO.userError s!"No path to new obstruction for {root}")

end
