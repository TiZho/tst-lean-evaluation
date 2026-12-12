import TST.LangevinSpatial
import TST.LangevinExpectation
import TST.LangevinAnnuli
import TST.LangevinCutoff
import TST.LangevinDuality
import TST.LangevinCompensation
import TST.LangevinMoments
import TST.GibbsStationary
import TST.LangevinDensity
import TST.RelativeComposition
import TST.FirstPassage
import TST.FieldPotential
import TST.ScoreMatching
import TST.CausalIdentification
import TST.CellMean
import TST.DiscreteLag
import TST.CausalAdjustment
import TST.Experiment
import TST.Decision
import TST.LangevinPath
import TST.Langevin
import TST.LocationFisher
import TST.CollectiveInteraction
import TSTGaussian
import TSTConvergence
import TSTPotentialBalance
import TST.InverseObservation
import TST.LagIdentification
import TST.SampledRotation
import TST.DiscreteIdentification
import TST.PartialInformation
import TST.IdentificationEnvelope
import TST.ObservedPotential
import TST.StatisticalCoupling
import TST.ConditionalMode
import TST.PrecisionGraph
import TST.GaussianRegression
import TST.ConditionalResponse
import TST.GaussianCoupling
import TST.ReconstructionExamples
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
      ``TST.StatisticalChanges.moving_energy,
      ``TST.GaussianDynamics.lyapunov, ``TST.GaussianDynamics.trace_correction,
      ``TST.GaussianDynamics.noise_factor, ``TST.GaussianFlow.from_point,
      ``TST.GaussianFlow.infinitesimal_moments, ``TST.GaussianFlow.evolve_zero,
      ``TST.GaussianFlow.innovation_integral, ``TST.GaussianFlow.stability, ``TST.GaussianFlow.innovation_psd,
      ``TST.GaussianFlow.semigroup, ``TST.GaussianFlow.invariant_iff,
      ``TST.GaussianRealization.port_output, ``TST.GaussianRealization.unforced_decay,
      ``TST.GaussianRealization.noise_integrand, ``TST.GaussianRealization.ou_generator,
      ``TST.GaussianRealization.ou_balance, ``TST.GaussianRealization.expected_balance, ``TST.GaussianDynamics.equilibrium_energy,
      ``TST.GaussianDynamics.stationary_power, ``TST.GaussianDynamics.mean_ratio,
      ``TST.GaussianDynamics.window_ratio, ``TST.GaussianDynamics.stationary_ratio,
      ``TST.InverseObservation.scalar_stationary, ``TST.InverseObservation.scalar_lag,
      ``TST.InverseObservation.lag_injective, ``TST.InverseObservation.rotating_stationary,
      ``TST.InverseObservation.rotating_spectrum, ``TST.InverseObservation.gross_flows,
      ``TST.InverseObservation.unseen_thresholds,
      ``TST.LagIdentification.step_covariances, ``TST.LagIdentification.lyapunov_of_stationary,
      ``TST.LagIdentification.reconstruct, ``TST.LagIdentification.gramian_psd,
      ``TST.LagIdentification.gaussian_stationary_step, ``TST.SampledRotation.alias_dual,
      ``TST.SampledRotation.rotation_innovation, ``TST.SampledRotation.alias_transition,
      ``TST.SampledRotation.sampled_marginal, ``TST.SampledRotation.alias_sampled,
      ``TST.SampledRotation.alias_process_law,
      ``TST.DiscreteIdentification.snapshot_equation, ``TST.DiscreteIdentification.mul_rightInverse,
      ``TST.DiscreteIdentification.estimate_error, ``TST.DiscreteIdentification.rightInverse_norm,
      ``TST.DiscreteIdentification.stability, ``TST.DiscreteIdentification.exact_recovery,
      ``TST.DiscreteIdentification.ambiguity,
      ``TST.PartialInformation.scalar_minimax, ``TST.PartialInformation.common_safe_iff,
      ``TST.PartialInformation.radius_refinement, ``TST.PartialInformation.commonActions_refinement,
      ``TST.IdentificationEnvelope.radius_formula, ``TST.IdentificationEnvelope.trajectory_bound,
      ``TST.IdentificationEnvelope.guard_transfer,
      ``TST.ObservedPotential.pullback, ``TST.ObservedPotential.linear_invisible,
      ``TST.GaussianModel.observed_hessian, ``TST.GaussianModel.observed_degenerate,
      ``TST.ReconstructionExamples.one_second, ``TST.ReconstructionExamples.relaxation_values,
      ``TST.ReconstructionExamples.expected_score, ``TST.ReconstructionExamples.mean_balance,
      ``TST.ReconstructionExamples.mean_trends, ``TST.ReconstructionExamples.cov_positive,
      ``TST.ReconstructionExamples.conditional_split, ``TST.ReconstructionExamples.correlated_modes,
      ``TST.ReconstructionExamples.nominal_guards, ``TST.ReconstructionExamples.monitoring,
      ``TST.ReconstructionExamples.reference_change, ``TST.ReconstructionExamples.hidden_state,
      ``TST.StatisticalCoupling.joint_potential, ``TST.StatisticalCoupling.first_partial,
      ``TST.StatisticalCoupling.mixed_partial, ``TST.StatisticalCoupling.information_zero_iff,
      ``TST.StatisticalCoupling.information_integral, ``TST.StatisticalCoupling.information_transport,
      ``TST.GaussianCoupling.three_couplings, ``TST.GaussianCoupling.marginals_covariance,
      ``TST.Langevin.gradient_coordinate, ``TST.Langevin.ito_generator,
      ``TST.Langevin.compensated_bound, ``TST.Langevin.compensated_adapted,
      ``TST.Langevin.compensated_martingale_of_stopped, ``TST.Langevin.weak_forward_of_stopped,
      ``TST.Langevin.brownian_martingale, ``TST.Langevin.affine_martingale,
      ``TST.Langevin.drift_energy, ``TST.Langevin.path_second_moment,
      ``TST.Langevin.brownian_driver_L2, ``TST.Langevin.langevin_process_bounds,
      ``TST.Langevin.exists_gibbs_started_langevin, ``TST.Langevin.exists_gibbs_started_compensation,
      ``TST.Langevin.generator_germ, ``TST.Langevin.localizedBackwardTest,
      ``TST.Langevin.localizedBackwardTest_residual, ``TST.Langevin.localizedBackwardTest_regions,
      ``TST.Langevin.localizedBackwardTest_bound, ``TST.Langevin.compact_backward_of_locally_differentiable_family,
      ``TST.Langevin.transition_generator_localize, ``TST.Langevin.bounded_generator_of_weak_forward,
      ``TST.Langevin.mollifiedCompactTransition_apply, ``TST.Langevin.mollifiedCompactTransition_derivative,
      ``TST.Langevin.mollifiedTransition_derivative, ``TST.Langevin.mollifiedTransition_residual,
      ``TST.Langevin.mollifiedTransition_approximation, ``TST.Langevin.backward_approximation_of_transitions,
      ``TST.Langevin.measurable_endpoint, ``TST.Langevin.drivenPath_contraction,
      ``TST.Langevin.wasserstein₂, ``TST.Langevin.wasserstein₂_lt_top,
      ``TST.Langevin.wasserstein₂_shared_noise, ``TST.Langevin.eq_of_wasserstein₂_zero,
      ``TST.Langevin.strongly_convex_langevin,
      ``TST.FiniteIto.representsIto_of_cuts, ``TST.FiniteIto.additiveResidual_cut_stable,
      ``TST.FiniteIto.RepresentsIto.centered, ``TST.Langevin.pd_coords, ``TST.Langevin.coordinate_ito_of_dynamics,
      ``TST.Langevin.sqrt_noise_covariance, ``TST.Langevin.potential_generator, ``TST.Langevin.negative_correction_example,
      ``TST.Langevin.dissipatedPower_nonneg, ``TST.Langevin.potential_ito,
      ``TST.Langevin.potential_sqrt_ito, ``TST.Langevin.potential_mean_balance,
      ``TST.Langevin.MeanFluxBalance.derivative, ``TST.Langevin.MeanFluxBalance.window,
      ``TST.Langevin.MeanFluxBalance.ratio, ``TST.Langevin.stationary_potential_ratio,
      ``TST.RelativeDissipation.tension_spec, ``TST.RelativeDissipation.tension_transport,
      ``TST.RelativeDissipation.tension_asymmetry, ``TST.RelativeDissipation.integral_law,
      ``TST.RelativeDissipation.density_tension, ``TST.RelativeDissipation.Parts.integral,
      ``TST.RelativeDissipation.fisher_nonneg, ``TST.RelativeDissipation.fisher_tensions,
      ``TST.RelativeDissipation.entropy_production, ``TST.RelativeDissipation.fixed_reference_dissipation,
      ``TST.RelativeDissipation.generator_current_adjoint, ``TST.RelativeDissipation.forward_density_velocity,
      ``TST.RelativeDissipation.weak_flow_dissipation,
      ``TST.RelativeDissipation.conditional_chain, ``TST.RelativeDissipation.joint_chain,
      ``TST.RelativeDissipation.joint_chain_real, ``TST.RelativeDissipation.event_bound,
      ``TST.RelativeDissipation.event_bound_extended,
      ``TST.FirstPassage.meanTime_nonneg, ``TST.FirstPassage.meanTime_right,
      ``TST.FirstPassage.meanTime_poisson, ``TST.FirstPassage.meanTime_flat,
      ``TST.FirstPassage.ReflectedDiffusion.reached, ``TST.FirstPassage.ReflectedDiffusion.stopping,
      ``TST.FirstPassage.ReflectedDiffusion.passage_measurable,
      ``TST.FirstPassage.ReflectedDiffusion.time_martingale,
      ``TST.FirstPassage.ReflectedDiffusion.truncated_balance,
      ``TST.FirstPassage.ReflectedDiffusion.passage_bound,
      ``TST.FirstPassage.ReflectedDiffusion.expected_passage,
      ``TST.FirstPassage.ReflectedDiffusion.mobility_scaling,
      ``TST.Langevin.expand_linear,
      ``TST.PathIncrements.exists_track, ``TST.PathIncrements.homotopy_invariant,
      ``TST.PathIncrements.exists_potential, ``TST.FieldPotential.exists_primitive,
      ``TST.FieldPotential.gradient_iff_cross_partials, ``TST.FieldPotential.unique_mod_constant,
      ``TST.FieldPotential.negative_quadratic,
      ``TST.ScoreMatching.tau_coordinate, ``TST.ScoreMatching.weighted_tension,
      ``TST.ScoreMatching.flux_identity, ``TST.ScoreMatching.cross_term,
      ``TST.ScoreMatching.matching_with_boundary, ``TST.ScoreMatching.score_matching,
      ``TST.ScoreMatching.objective_bound, ``TST.ScoreMatching.gibbs_tension,
      ``TST.ScoreMatching.div_gradient, ``TST.ScoreMatching.gradient_matching,
      ``TST.CausalIdentification.observational_equivalence, ``TST.CausalIdentification.joint_probability,
      ``TST.CausalIdentification.observed_covariance, ``TST.CausalIdentification.nondegenerate,
      ``TST.CausalIdentification.intervention_means,
      ``TST.CausalIdentification.intervention_counterexample, ``TST.CausalIdentification.identified_iff,
      ``TST.CausalIdentification.sample_equivalence, ``TST.CausalIdentification.estimator_lower_bound,
      ``TST.CellMean.mem_pattern, ``TST.CellMean.selection_ae,
      ``TST.CellMean.conditional_product, ``TST.CellMean.selected_sum,
      ``TST.CellMean.concentration, ``TST.CellMean.mean_of_regression,
      ``TST.CellMean.bias, ``TST.CellMean.joint_confidence,
      ``TST.LagIdentification.propagated_lp, ``TST.DiscreteLag.cross_eq_moment,
      ``TST.DiscreteLag.residual_moment, ``TST.DiscreteLag.lag_decomposition,
      ``TST.DiscreteLag.reconstruct, ``TST.DiscreteLag.stationary_identification,
      ``TST.DiscreteLag.risk_gap, ``TST.DiscreteLag.best_linear_predictor,
      ``TST.CausalAdjustment.conditional_law_local, ``TST.CausalAdjustment.at_action,
      ``TST.CausalAdjustment.conditional_identification, ``TST.CausalAdjustment.population_law,
      ``TST.CausalAdjustment.identified_by_observations, ``TST.CausalAdjustment.conditional_mean,
      ``TST.CausalAdjustment.adjustment_formula, ``TST.CausalAdjustment.average_effect,
      ``TST.Experiment.gibbs, ``TST.Experiment.joint_nonneg,
      ``TST.Experiment.predictive_nonneg, ``TST.Experiment.posterior_nonneg,
      ``TST.Experiment.predictive_sum, ``TST.Experiment.posterior_sum,
      ``TST.Experiment.posterior_support, ``TST.Experiment.bayes,
      ``TST.Experiment.posterior_average, ``TST.Experiment.information_support,
      ``TST.Experiment.information_likelihood, ``TST.Experiment.information_entropy,
      ``TST.Experiment.posterior_gibbs, ``TST.Experiment.information_nonneg,
      ``TST.Experiment.information_zero_iff_posterior, ``TST.Experiment.information_zero_iff,
      ``TST.Experiment.expected_entropy, ``TST.Experiment.surprise_entropy,
      ``TST.Experiment.follow_joint, ``TST.Experiment.follow_predictive,
      ``TST.Experiment.follow_posterior, ``TST.Experiment.information_chain,
      ``TST.Decision.value_le, ``TST.Decision.value_attained,
      ``TST.Decision.oracle_le_value, ``TST.Decision.posterior_average,
      ``TST.Decision.expected_regret, ``TST.Decision.voi_bounds,
      ``TST.Decision.voi_zero_of_common, ``TST.Decision.voi_zero_iff,
      ``TST.Decision.weak_equivalence, ``TST.Decision.cost_equivalence,
      ``TST.Decision.cost_implies_weak, ``TST.Decision.exists_class_loss,
      ``TST.Decision.risk_by_class, ``TST.Decision.terminal_quotient,
      ``TST.Decision.voi_zero_of_class_law, ``TST.Decision.regret_le_twice,
      ``TST.Decision.weak_equivalence_counterexample, ``TST.Decision.information_without_value,
      ``TST.Langevin.vector_increment_laws, ``TST.Langevin.factored_restart_laws,
      ``TST.Langevin.SolvesLangevin, ``TST.Langevin.SolvesLangevin.unique,
      ``TST.Langevin.langevin_existence_and_invariance, ``TST.Langevin.gibbs_transition_invariant,
      ``TST.Langevin.gibbs_invariant_of_joint_increments, ``TST.Langevin.exists_gibbs_invariant_langevin,
      ``TST.Langevin.coordinate_compensation_of_dynamics, ``TST.Langevin.weak_forward_of_coordinate_compensation,
      ``TST.Langevin.factoredDriver, ``TST.Langevin.factoredDriver_adapted,
      ``TST.Langevin.drivenPath_weak_forward, ``TST.Langevin.drivenPath_continuous_time_state,
      ``TST.Langevin.expectedTest_joint, ``TST.Langevin.compactTransition,
      ``TST.Langevin.compactTransition_continuous, ``TST.Langevin.compactTransition_derivative,
      ``TST.Langevin.brownian_compactTransition_derivative, ``TST.Langevin.expectedTest_brownian_derivative,
      ``TST.Langevin.brownian_backward_compact_derivative,
      ``TST.Langevin.mollify_lipschitz, ``TST.Langevin.spatial_approximation,
      ``TST.Langevin.translated_lipschitz, ``TST.Langevin.driven_adapted,
      ``TST.Langevin.drivenPath_translate, ``TST.Langevin.expectedTest_translation_error,
      ``TST.Langevin.expectedTest_mollify_error,
      ``TST.Langevin.drivenPath_spec, ``TST.Langevin.drivenPath_initial,
      ``TST.Langevin.drivenPath_dist, ``TST.Langevin.drivenPath_restart,
      ``TST.Langevin.expectedTest_initial, ``TST.Langevin.expectedTest_bound,
      ``TST.Langevin.expectedTest_lipschitz, ``TST.Langevin.expectedTest_continuous_time,
      ``TST.Langevin.compact_terminal_lipschitz, ``TST.Langevin.expectedBackward_derivative_bound,
      ``TST.Langevin.expectedBackward_bounds, ``TST.Langevin.expectedBackward_generator_error,
      ``TST.Langevin.drivenPath_drift_stability, ``TST.Langevin.expectedTest_drift_stability,
      ``TST.Langevin.smooth_expectedTest_approximation, ``TST.Langevin.expectedTest_compose,
      ``TST.Langevin.expectedBackward,
      ``TST.Langevin.meanBackwardTest, ``TST.Langevin.meanBackwardTest_residual,
      ``TST.Langevin.annular_error_bounded, ``TST.Langevin.compact_backward_of_bounded_family,
      ``TST.Langevin.backward_approximation_of_global_families,
      ``TST.Langevin.spatialCutoff_properties, ``TST.Langevin.spatialCutoff_derivative_bounds,
      ``TST.Langevin.langevinGenerator_mul, ``TST.Langevin.cutoffBackwardTest,
      ``TST.Langevin.cutoffBackwardTest_residual, ``TST.Langevin.cutoffBackwardTest_regions,
      ``TST.Langevin.spatialCutoff_preserves_terminal, ``TST.Langevin.cutoffBackwardTest_bound,
      ``TST.Langevin.measure_eq_of_compact_tests, ``TST.Langevin.WeakForward.continuousOn_pairing,
      ``TST.Langevin.WeakForward.hasDerivWithinAt_pairing,
      ``TST.Langevin.gibbs_initial_pairing_derivative, ``TST.Langevin.WeakForward.backward_test_derivative,
      ``TST.Langevin.weak_forward_comparison, ``TST.Langevin.weak_forward_unique_of_backward_approximation,
      ``TST.Langevin.gibbs_invariant_of_backward_approximation, ``TST.Langevin.smooth_drift_approximation,
      ``TST.Langevin.coordinate_ito_generator, ``TST.Langevin.coordinate_residual_eq,
      ``TST.Langevin.exists_gibbs_started_weak_forward,
      ``TST.Langevin.gibbs_integral, ``TST.Langevin.gibbs_probability, ``TST.Langevin.gibbs_parts,
      ``TST.Langevin.gibbs_generator_zero, ``TST.Langevin.gibbs_second_moment,
      ``TST.Langevin.gibbs_weak_forward, ``TST.Langevin.weak_forward_of_martingale,
      ``TST.Langevin.generator_test, ``TST.Langevin.langevin_marginals_weak_forward,
      ``TST.Langevin.exists_on_horizon, ``TST.Langevin.prefix_unique, ``TST.Langevin.exists_global_path,
      ``TST.Langevin.input_stability, ``TST.Langevin.solutionPath_spec,
      ``TST.Langevin.solutionPath_adapted, ``TST.Langevin.exists_adapted_langevin,
      ``TST.Langevin.normalized, ``TST.Langevin.density_partial, ``TST.Langevin.gibbs_current,
      ``TST.Langevin.stationary, ``TST.Langevin.drift_lipschitz, ``TST.Langevin.drift_growth,
      ``TST.Langevin.synchronous_stability,
      ``TST.LocationFisher.location_score, ``TST.LocationFisher.integration_by_parts,
      ``TST.LocationFisher.centered, ``TST.LocationFisher.mean_stiffness,
      ``TST.LocationFisher.precision_quadratic, ``TST.LocationFisher.residual,
      ``TST.LocationFisher.information_bound, ``TST.LocationFisher.equality_iff_gaussian,
      ``TST.CollectiveInteraction.potential_sum, ``TST.CollectiveInteraction.anchored_factors,
      ``TST.CollectiveInteraction.integrate_last, ``TST.CollectiveInteraction.positive_mass,
      ``TST.CollectiveInteraction.pair_marginals, ``TST.CollectiveInteraction.single_marginals,
      ``TST.CollectiveInteraction.normalized_mass, ``TST.CollectiveInteraction.even_parity,
      ``TST.CollectiveInteraction.distinct_laws,
      ``TST.ConditionalMode.local_mode, ``TST.ConditionalMode.gain_bound, ``TST.PrecisionGraph.bivariate,
      ``TST.PrecisionGraph.conditional_pair,
      ``TST.GaussianRegression.mean_derivative, ``TST.GaussianRegression.residual_pos,
      ``TST.GaussianRegression.precision_blocks, ``TST.GaussianRegression.joint_law,
      ``TST.GaussianRegression.conditional_measurable, ``TST.GaussianRegression.conditional_law,
      ``TST.ConditionalResponse.mean_eq_integral,
      ``TST.ConditionalResponse.moment_derivative, ``TST.ConditionalResponse.conditional_response,
      ``TST.ConditionalResponse.mean_derivative_covariance,
      ``TST.GaussianCoupling.distinct_laws, ``TST.GaussianCoupling.positive_density,
      ``TST.SampledRotation.integer_samples, ``TST.SampledRotation.half_step_distinct] do
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{name} dépend de l'axiome non autorisé {dep}"
    logInfo m!"{name} — {deps.toList}"
