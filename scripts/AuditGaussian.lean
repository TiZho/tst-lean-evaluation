import TSTGaussian
import TST.Calibration
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  for name in [``TST.GaussianModel.inverse_covariance,
      ``TST.GaussianModel.geometry,
      ``TST.GaussianModel.whiten_sample,
      ``TST.GaussianModel.density,
      ``TST.GaussianModel.anchored,
      ``TST.GaussianModel.twice_law,
      ``TST.GaussianModel.mean_energy,
      ``TST.GaussianModel.coverage,
      ``TST.GaussianModel.gaussian_factor,
      ``TST.GaussianModel.density_ratio, ``TST.GaussianModel.white_gradient, ``TST.Calibration.coverage] do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{name} dépend de l'axiome non autorisé {dep}"
    logInfo m!"{name} — {deps.toList}"
