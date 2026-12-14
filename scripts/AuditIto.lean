import TSTLocalIto
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  for name in [``MathFin.FilteredIto.CommonIto.ito_formula_stochasticIntegral,
      ``TST.Generator.two_trace, ``TST.Generator.twoGenerator_eq, ``TST.Generator.ito_two,
      ``TST.FiniteIto.finite_bounded_random,
      ``TST.FiniteIto.compact_test,
      ``TST.FiniteIto.random_residual_representation,
      ``TST.FiniteIto.compact_residual_integrable,
      ``TST.FiniteIto.compact_residual_condExp,
      ``TST.FiniteIto.RepresentsIto, ``TST.FiniteIto.additive_compact_ito,
      ``TST.FiniteIto.additive_compact_compensation,
      ``TST.FiniteIto.real_time,
      ``TST.FiniteIto.finite_bounded,
      ``TST.FiniteIto.cut_test,
      ``TST.FiniteIto.cut_near,
      ``TST.FiniteIto.stabilizes,
      ``TST.FiniteIto.finite_ito,
      ``TST.FiniteIto.generator_eq,
      ``TST.FiniteIto.compensator_eq,
      ``TST.FiniteIto.regular,
      ``TST.FiniteIto.process_ito,
      ``TST.FiniteIto.mean_balance,
      ``TST.FiniteIto.differentiate_mean,
      ``TST.FiniteIto.storage_smooth,
      ``TST.FiniteIto.quadratic_ito,
      ``TST.FiniteIto.expected_ito,
      ``TST.FiniteIto.quadratic_generator,
      ``TST.Predictable.ContinuousKernel.rep,
      ``TST.Predictable.density,
      ``TST.Predictable.bracket_bound,
      ``TST.Predictable.same_driver,
      ``TST.Predictable.cross_driver,
      ``TST.LocalIto.assemble_integrable,
      ``TST.LocalIto.ofStopped,
      ``TST.LocalIto.on_level,
      ``TST.LocalIto.stabilizes,
      ``TST.LocalIto.local_ito,
      ``TST.LocalIto.level_centered,
      ``TST.LocalIto.centered_of_dominated,
      ``TST.LocalIto.generator_eq,
      ``TST.LocalIto.products_integrable,
      ``TST.LocalIto.correction_eq,
      ``TST.LocalIto.regular,
      ``TST.LocalIto.process_ito,
      ``TST.LocalIto.mean_balance,
      ``TST.LocalIto.expected_ito,
      ``TST.LocalIto.spike_zero,
      ``TST.LocalIto.spike_integrability,
      ``TST.LocalIto.pointwise_failure] do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{name} dépend de l'axiome non autorisé {dep}"
    logInfo m!"{name} — {deps.toList}"
