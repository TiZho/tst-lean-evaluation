import TSTV10
import Lean.Util.CollectAxioms

open Lean Elab Command

-- Include every theorem in the exploratory namespace, including future additions.
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if (`TST.V10).isPrefixOf name && info.isTheorem then
      count := count + 1
      for dep in ← Lean.collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
          throwError "{name} dépend de l'axiome non autorisé {dep}"
      logInfo m!"{name} vérifié"
  if count == 0 then
    throwError "Aucun théorème v0.10 chargé"
  logInfo m!"{count} déclarations de preuve v0.10 contrôlées (auxiliaires Lean compris)"
