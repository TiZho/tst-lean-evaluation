import TSTIto
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  for name in [``MathFin.FilteredIto.CommonIto.ito_formula_stochasticIntegral,
      ``TST.Generator.two_trace, ``TST.Generator.twoGenerator_eq, ``TST.Generator.ito_two] do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{name} dépend de l'axiome non autorisé {dep}"
    logInfo m!"{name} — {deps.toList}"
