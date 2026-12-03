# Proof index

The tables link the paper’s numbered results to their main Lean declarations.

## Covariance uncertainty and observation gain

| Result | Title | Lean declarations |
|---|---|---|
| Theorem 3.1 | A uniform recovery comparison | [uniform_recovery_comparison](Paper/UniformComparison.lean#L17) · [covariance_noiseless_identification](Paper/EllipsoidInner.lean#L75) |
| Proposition 3.2 | Strict gain for a scalar target | [scalar_strict_gain](Paper/ScalarGain.lean#L115) |
| Proposition 3.3 | Noise threshold for full-state gain | [covariance_noise_threshold](Paper/FullState.lean#L145) |
| Proposition 3.4 | Least number of observations for full-state gain | [proposition_3_4](Topology/PlateauTopology.lean#L8) · [observation_count](Paper/PlateauTopology.lean#L31) |
| Theorem 3.5 | Selection through the ellipsoid | [selection_transfer](Paper/TargetSelectionTransfer.lean#L14) · [covariance_selection_positive](Paper/TargetSelectionTransfer.lean#L53) · [covariance_selection_noiseless](Paper/TargetSelectionTransfer.lean#L86) · [selection_positive](Paper/TargetSelection.lean#L110) · [selection_noiseless](Paper/TargetSelectionZero.lean#L133) |
| Proposition 4.1 | Loss of joint information | [loss_of_joint_information](Paper/JointLoss.lean#L112) · [normalized_geometric_risk_diverges](Paper/JointLoss.lean#L260) · [sharp_cluster_distance](Paper/JointLossClusters.lean#L67) · [geometric_loss_ratio](Paper/JointLoss.lean#L235) |
| Lemma A.1 | Two-quadratic duality | [two_quadratic_duality](Paper/TwoQuadratic.lean#L323) |
| Lemma A.2 | Recovery on an ellipsoid | [ellipsoid_risk_squared](Paper/Ellipsoid.lean#L337) · [positive_noise_decoder](Paper/Ellipsoid.lean#L207) · [optimal_rule_of_minimizing_pair](Paper/Ellipsoid.lean#L356) · [zero_noise_decoder](Paper/Ellipsoid.lean#L265) |
| Lemma B.1 | Capped compression | [capped_compression](Paper/GeometryCheck.lean#L98) · [capped_top_completion](Paper/GeometryCheck.lean#L107) |
| Lemma B.2 | Realizable differences | [realizable_differences](Paper/GapSharpness.lean#L190) |
| Lemma B.3 | Weighted Sylvester estimate | [weighted_sylvester_spread](Paper/WeightedSylvester.lean#L169) · [weighted_sylvester_dimension](Paper/SylvesterDimension.lean#L223) |
| Lemma D.1 | Exact capped completion | [exact_capped_completion](Paper/Completion.lean#L193) |

## Linear recovery and scalar targets

| Result | Title | Lean declarations |
|---|---|---|
| Theorem 5.1 | Information, target dimension, and spectral complexity | [theorem_5_1](Paper/PriceTheorems.lean#L26) · [window_risk](Paper/NoiseWindowBound.lean#L24) |
| Proposition 5.2 | Spectral complexity without a rank constraint | [proposition_5_2](Paper/PriceTheorems.lean#L54) |
| Proposition 5.3 | Prescribed noise without a rank constraint | [proposition_5_3](Paper/PriceTheorems.lean#L71) · [projected_recovery](Paper/NoiseWindowTransfer.lean#L21) |
| Proposition 6.1 | Recovery as an extension problem | [risk_eq_sup_fiberRadius](Paper/FiberRisk.lean#L76) · [linearRisk_isLeast_extension](Paper/Extension.lean#L149) · [scalarRisk_isLeast_support](Paper/Extension.lean#L378) · [kernelNorm_isGreatest](Paper/SharpExtension.lean#L230) · [linearRisk_le_spherical_of_scalar_comparison](Paper/SharpExtension.lean#L203) · [ambiguity_max_le_vector_risk](Paper/FiberRisk.lean#L165) · [kernelNorm_le_linearRisk](Paper/Extension.lean#L209) · [linearRisk_le_sphericalConstant](Paper/SharpExtension.lean#L192) · [sphericalConstant_le_sqrt](Paper/SphericalConstant.lean#L43) · [scalarRisk_hull_max](Paper/SharpExtension.lean#L266) · [scalarRisk_ambiguity_max](Paper/SharpExtension.lean#L294) |
| Theorem 6.2 | Exact scalar linearization price | [exact_scalar_linearization_price](ScalarPrice.lean#L66) |
| Proposition 6.3 | Scalar price for a separated top eigenvalue | [separated_top_scalar_price](Paper/RankOneClassification.lean#L12) |
| Corollary 6.4 | A semidefinite outer body with comparison factor three | [joint_outer_scalar](Paper/JointOuter.lean#L46) · [joint_scalar_comparison](Paper/JointOuterRisk.lean#L35) |
| Theorem 6.5 | Strict two-state energy bound | [hyperplane_family_strict_energy](Paper/HyperplaneFamily.lean#L51) · [fixed_axes_energy](Paper/EnergySharpness.lean#L26) · [fixed_axes_energy_tendsto](Paper/EnergySharpness.lean#L52) |
| Corollary 6.6 | Covariance models of codimension one | [codimOne_energy_price](Paper/CodimOne.lean#L76) · [covariance_zero_amplitude](Paper/CodimOne.lean#L50) |

## Convex outer sets, Gaussian estimates and extension

| Result | Title | Lean declarations |
|---|---|---|
| Theorem 7.1 | A semidefinite outer body for vector recovery | [deep_outer_body](Paper/DeepOuter.lean#L23) · [joint_outer_vector](Paper/JointOuter.lean#L71) · [body_zero_radius](Paper/DeepOuterDegenerate.lean#L42) · [body_no_deep](Paper/DeepOuterDegenerate.lean#L22) · [body_zero_amplitude](Paper/DeepOuterDegenerate.lean#L14) |
| Lemma 7.2 | Exact lifts | [exact_lifts](Paper/ExactLiftsStatement.lean#L31) |
| Lemma 7.3 | Graph realization at the Sylvester residual cost | [graph_realization](Paper/GraphRealization.lean#L206) · [rotation_fixed_summand](Paper/GraphRealization.lean#L286) |
| Theorem 8.1 | Triangular Gaussian estimate | [triangular_gaussian](Paper/TriangularGaussian.lean#L45) |
| Lemma 9.1 | Threshold structure | [threshold_structure](Paper/ThresholdStructure.lean#L14) · [exists_row_certificate](Paper/TriangularLower.lean#L177) · [triangular_singular_values](Paper/TriangularSingularValues.lean#L44) |
| Theorem 9.2 | Gaussian bound for a positive Cauchy body | [cauchy_gaussian_measure](Paper/CauchyGaussian.lean#L95) · [psi_growth](Paper/CauchyGaussian.lean#L55) |
| Theorem 10.1 | Linear recovery from a convex constraint on squares | [theorem_10_1](Paper/Theorem10_1.lean#L16) |
| Corollary 10.2 | Spectral recovery guarantee | [corollary_10_2_all](Paper/Theorem10_2.lean#L24) |
| Corollary 10.3 | Target selection by quadratic bounds | [theorem_10_3](Paper/Theorem10_3.lean#L53) · [optimal_frame_certificate](Paper/Theorem10_3.lean#L14) |
| Lemma 10.4 | Extension from a subspace of finite codimension | [theorem_10_4](Paper/Theorem10_4.lean#L12) |

## Lower bounds and fixed experiments

| Result | Title | Lean declarations |
|---|---|---|
| Proposition 11.1 | Recovery from a cube image | [recovery_from_cube_image](Paper/CubeExperiment.lean#L20) |
| Proposition 11.2 | The rescaled deep-tail image | [rescaled_tail_image](Paper/RescaledTail.lean#L47) |
| Proposition 11.3 | A cube in a linear image of the state class | [covariance_cube](Paper/CubeStatements.lean#L25) · [covariance_cube_absolute](Paper/CubeStatements.lean#L37) |
| Corollary 11.4 | The price on a positive Cauchy body | [cauchy_vector_prices](Paper/CubeStatements.lean#L50) |
| Theorem 11.5 | Fixed-experiment limits | [fixed_experiment_limits](Paper/FixedLimits.lean#L28) |
| Corollary 11.6 | Equality of the first-order errors | [first_order_equality](Paper/FixedCorollary.lean#L13) |
| Proposition H.1 | Support in dyadic midpoint directions | [midpoint_support](Paper/WaveletSupport.lean#L89) · [midpoint_witness](Paper/WaveletSupport.lean#L32) · [lower_dimension_inversion](Paper/AnalysisCheck.lean#L23) |
| Lemma J.1 | Graphs over the nominal leading space | [admissible_graph](Paper/LocalGraphFrame.lean#L71) · [realize_graph](Paper/LocalGraphRealization.lean#L22) · [state_inclusions](Paper/LocalGraphRealization.lean#L94) |

The [topology project](Topology/PlateauTopology.lean) proves the observation-count result using Borsuk–Ulam. For optimal target selection, the linked declarations cover arbitrary optimal choices. See the [proof notes](docs/ERRATA-AND-DEVIATIONS.md) for details on the spectral window and triangular estimates.
