import Upgrade
import Lean.Util.CollectAxioms

/- Extract theorem names and signatures from elaborated modules, including
private lemmas with source locations. The axiom audit also visits internal
compiler-generated declarations without a manuscript-facing name. -/
open Lean in
run_cmd do
  let env ← getEnv
  IO.println "declaration\tsource\tline\tvisibility\taxioms\ttype"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Upgrade).isPrefixOf mod || (`LatticeFiltration).isPrefixOf mod do continue
    for c in data.constants do
      let .thmInfo info := c | continue
      let n := privateToUserName c.name
      if n.isInternal then continue
      let some loc ← findDeclarationRanges? c.name | continue
      let path := "lean/" ++ (mod.toString.replace "." "/") ++ ".lean"
      let vis := if isPrivateName c.name then "private" else "public"
      let ax := (← collectAxioms c.name).map toString
      let sig ← Elab.Command.liftTermElabM do
        return (← Meta.ppExpr info.type).pretty 1000000
      let sig := sig.replace "\n" " " |>.replace "\t" " "
      IO.println s!"{n}\t{path}\t{loc.selectionRange.pos.line}\t{vis}\t{String.intercalate "," ax.toList.mergeSort}\t{sig}"
