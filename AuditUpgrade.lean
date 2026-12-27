import Upgrade
import Lean.Util.CollectAxioms

/- Check every theorem constant, including private and generated ones, in
both local libraries. No declaration names are selected by a text scan. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Upgrade).isPrefixOf mod || (`LatticeFiltration).isPrefixOf mod do continue
    modules := modules + 1
    let mut localCount := 0
    for c in data.constants do
      if let .axiomInfo _ := c then throwError "Local axiom {c.name}"
      if let .thmInfo _ := c then
        localCount := localCount + 1
        let deps ← collectAxioms c.name
        for d in deps do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains d do
            throwError "Forbidden dependency {d} in {c.name}"
    count := count + localCount
    IO.println s!"{mod}\t{localCount}"
  unless modules > 15 && count > 244 do throwError "Missing verification modules"
  IO.println s!"Passed {modules} modules, {count} theorem constants"
