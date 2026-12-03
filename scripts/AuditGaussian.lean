import TSTGaussian
import TST.Calibration
import TST.StatisticalChanges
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
      ``TST.GaussianModel.density_ratio, ``TST.GaussianModel.white_gradient, ``TST.Calibration.coverage,
      ``TST.StatisticalChanges.transported_apply,
      ``TST.StatisticalChanges.density_change,
      ``TST.StatisticalChanges.anchored_change,
      ``TST.StatisticalNormalization.quantile_coordinates,
      ``TST.StatisticalChanges.inverse_rate,
      ``TST.StatisticalChanges.moving_energy] do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{name} dépend de l'axiome non autorisé {dep}"
    logInfo m!"{name} — {deps.toList}"
