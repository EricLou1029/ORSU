import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.CovarianceBilinDual
import Mathlib.Probability.HasLaw

/-! Covariance operators on real separable Banach spaces, with the domain
and codomain of Koltchinskii–Lounici (2017). The sample uses the known zero
mean, so its normalization is the number of observations. -/
noncomputable section
namespace Paper.KLCovariance

open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Choose the operator-norm topology for both operator spaces.
@[reducible] local instance (priority := 2000) dualTopology : TopologicalSpace (StrongDual ℝ E) :=
  (inferInstance : NormedAddCommGroup (StrongDual ℝ E)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

@[reducible] local instance (priority := 2000) operatorTopology : TopologicalSpace (StrongDual ℝ E →L[ℝ] E) :=
  (inferInstance : NormedAddCommGroup (StrongDual ℝ E →L[ℝ] E)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- The operator taking a continuous linear functional `u` to `u x • x`. -/
def observation (x : E) : StrongDual ℝ E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ ℝ x).smulRight x

@[simp] theorem observation_apply (x : E) (u : StrongDual ℝ E) :
    observation x u = (u x) • x := rfl

theorem continuous_observation : Continuous (observation (E := E)) := by
  change Continuous (fun x : E => ContinuousLinearMap.smulRightL ℝ (StrongDual ℝ E) E
    (ContinuousLinearMap.apply ℝ ℝ x) x)
  fun_prop

theorem norm_observation_le (x : E) : ‖observation x‖ ≤ ‖x‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro u
  rw [observation_apply, norm_smul]
  calc ‖u x‖ * ‖x‖ ≤ (‖u‖ * ‖x‖) * ‖x‖ := by gcongr; exact u.le_opNorm x
    _ = _ := by ring

/-- The empirical second moment for a centered population, as a map E* → E. -/
def empirical {n : ℕ} (sample : Fin n → E) : StrongDual ℝ E →L[ℝ] E :=
  (n : ℝ)⁻¹ • ∑ i, observation (sample i)

@[simp] theorem empirical_apply {n : ℕ} (sample : Fin n → E) (u : StrongDual ℝ E) :
    empirical sample u = (n : ℝ)⁻¹ • ∑ i, (u (sample i)) • sample i := by
  simp [empirical]

theorem continuous_empirical {n : ℕ} : Continuous (empirical (n := n) (E := E)) := by
  unfold empirical
  have hi (i : Fin n) : Continuous (fun s : Fin n → E => observation (s i)) :=
    (continuous_observation (E := E)).comp (continuous_apply i)
  exact (continuous_finsetSum Finset.univ (fun i _ => hi i)).const_smul (n : ℝ)⁻¹

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] (μ : Measure E)

/-- The population second moment of the centered model. -/
def population : StrongDual ℝ E →L[ℝ] E := ∫ x, observation x ∂μ

@[reducible] local instance (priority := 2000) : ContinuousENorm (StrongDual ℝ E →L[ℝ] E) :=
  @SeminormedAddGroup.toContinuousENorm _
    (inferInstance : NormedAddCommGroup (StrongDual ℝ E →L[ℝ] E)).toSeminormedAddCommGroup.toSeminormedAddGroup

theorem integrable_observation (h : MemLp id 2 μ) : Integrable (observation (E := E)) μ := by
  apply (h.integrable_norm_pow (p := 2) (by decide)).mono'
    continuous_observation.aestronglyMeasurable
  exact ae_of_all μ norm_observation_le

theorem population_apply (h : MemLp id 2 μ) (u : StrongDual ℝ E) :
    population μ u = ∫ x, (u x) • x ∂μ :=
  ContinuousLinearMap.integral_apply (integrable_observation μ h) u

/-- The actual covariance under centering, tested against arbitrary elements of E*. -/
theorem pairing_population [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (u v : StrongDual ℝ E) :
    v (population μ u) = covarianceBilinDual μ u v := by
  have h := IsGaussian.memLp_two_id (μ := μ)
  rw [population_apply μ h, covarianceBilinDual_apply' h]
  simp only [id_eq, hμ, sub_zero]
  have hi : Integrable (fun x : E => u x • x) μ := by
    apply ((h.integrable_norm_pow (p := 2) (by decide)).const_mul ‖u‖).mono' (by fun_prop)
    apply ae_of_all
    intro x
    rw [norm_smul, id_eq, pow_two, ←mul_assoc]
    exact mul_le_mul_of_nonneg_right (u.le_opNorm x) (norm_nonneg x)
  rw [←v.integral_comp_comm hi]
  simp

/-- The effective rank defined by Koltchinskii–Lounici. -/
def effectiveRank : ℝ := (∫ x, ‖x‖ ∂μ) ^ 2 / ‖population μ‖

theorem gaussian_dirac_of_population_zero [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (hC : population μ = 0) : μ = Measure.dirac 0 := by
  rw [←hμ]
  apply IsGaussian.eq_dirac_of_variance_eq_zero
  intro u
  rw [←covarianceBilinDual_self_eq_variance (IsGaussian.memLp_two_id (μ := μ)),
    ←pairing_population μ hμ, hC]
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integrable_average {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} (F : Fin n → Ω → G) (hf : ∀ i, Integrable (F i) P) :
    Integrable (fun ω => (n : ℝ)⁻¹ • ∑ i, F i ω) P :=
  (integrable_finsetSum Finset.univ (fun i _ => hf i)).smul (n : ℝ)⁻¹

private theorem integral_average {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} (F : Fin n → Ω → G) (hf : ∀ i, Integrable (F i) P) :
    (∫ ω, (n : ℝ)⁻¹ • ∑ i, F i ω ∂P) = (n : ℝ)⁻¹ • ∑ i, ∫ ω, F i ω ∂P := by
  rw [integral_smul, integral_finsetSum _ (fun i _ => hf i)]

theorem empirical_ae_eq_of_population_zero [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (hC : population μ = 0) {n : ℕ} (X : Fin n → Ω → E)
    (law : ∀ i, HasLaw (X i) μ P) :
    (fun ω => empirical (fun i => X i ω)) =ᵐ[P] (fun _ => population μ) := by
  have hdir := gaussian_dirac_of_population_zero μ hμ hC
  have hsample (i) : X i =ᵐ[P] fun _ => 0 :=
    (hdir ▸ law i : HasLaw (X i) (Measure.dirac 0) P).ae_eq_of_dirac
  filter_upwards [ae_all_iff.mpr hsample] with ω hω
  ext u
  simp [empirical_apply, hω, hC]

theorem integrable_empirical (h : MemLp id 2 μ) {n : ℕ} (X : Fin n → Ω → E)
    (law : ∀ i, HasLaw (X i) μ P) :
    Integrable (fun ω => empirical (fun i => X i ω)) P := by
  have hrow (i : Fin n) : Integrable (fun ω => observation (X i ω)) P := by
    have hm : Integrable observation (P.map (X i)) := (law i).map_eq ▸ integrable_observation μ h
    exact hm.comp_aemeasurable (law i).aemeasurable
  exact integrable_average (fun i ω => observation (X i ω)) hrow

/-- The centered sample covariance is unbiased for any common square-integrable
law. Independence is only needed for estimates on its fluctuations. -/
theorem integral_empirical (h : MemLp id 2 μ) {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) :
    ∫ ω, empirical (fun i => X i ω) ∂P = population μ := by
  have hrow (i : Fin n) : Integrable (fun ω => observation (X i ω)) P := by
    have hm : Integrable observation (P.map (X i)) := (law i).map_eq ▸ integrable_observation μ h
    exact hm.comp_aemeasurable (law i).aemeasurable
  have ex (i : Fin n) : ∫ ω, observation (X i ω) ∂P = population μ :=
    (law i).integral_comp (integrable_observation μ h).aestronglyMeasurable
  unfold empirical
  rw [integral_average (fun i ω => observation (X i ω)) hrow]
  simp only [ex,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- First symmetrization step in the expectation bound. Integrating a second
sample removes the deterministic population operator from the discrepancy. -/
theorem deviation_le_decoupled_integral [IsProbabilityMeasure P] (h : MemLp id 2 μ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → E) (X : Fin n → Ω → E)
    (law : ∀ i, HasLaw (X i) μ P) :
    ‖empirical x - population μ‖ ≤
      ∫ ω, ‖empirical x - empirical (fun i => X i ω)‖ ∂P := by
  have avg : (∫ ω, empirical x - empirical (fun i => X i ω) ∂P) =
      empirical x - population μ := by
    rw [integral_sub (integrable_const _) (integrable_empirical μ h X law),
      integral_const, integral_empirical μ h hn X law]
    simp
  rw [←avg]
  exact norm_integral_le_integral_norm _

end Paper.KLCovariance
