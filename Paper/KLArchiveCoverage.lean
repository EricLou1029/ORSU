import Paper.KLArchiveRiesz
import Paper.KLConsequences
import Paper.ArchiveReporting
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! From the Gaussian covariance concentration theorem to the archive event
and the simultaneous reporting statement of §13 and Appendix I. -/
noncomputable section
namespace Paper.GaussianArchive
open MeasureTheory ProbabilityTheory Real Set Paper.KLCovariance ScalarPrice
open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- The Hilbert-space instance of (2.8), required only at nonzero covariance. -/
def GaussianCovarianceTail (P : Measure Ω) (X : Fin n → Ω → Space d) (K : ℝ) : Prop :=
  ∀ (μ : Measure (Space d)) [IsGaussian μ], (∫ x, x ∂μ) = 0 → population μ ≠ 0 →
    0 < n → (∀ i, HasLaw (X i) μ P) → iIndepFun X P →
    ∀ t ≥ (1 : ℝ), 1-exp (-t) ≤ P.real {ω | ‖empirical (fun i => X i ω) - population μ‖ ≤
      K*‖population μ‖*fourTerms n (effectiveRank μ) t}

private theorem centered_population_eq (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → Space d}
    (gauss : HasGaussianLaw Y P) (center : ∫ ω, Y ω ∂P = 0) (C : Endom d)
    (cov : ∀ u v, ⟪v,C u⟫ = covariance (fun ω => ⟪u,Y ω⟫) (fun ω => ⟪v,Y ω⟫) P) :
    populationCovariance P Y = C := by
  have mz (v : Space d) : (∫ ω, ⟪v,Y ω⟫ ∂P) = 0 := by
    rw [integral_inner gauss.integrable v, center, inner_zero_right]
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℝ
  intro v
  rw [populationCovariance_inner P gauss.memLp_two, cov, covariance, mz, mz]
  apply integral_congr_ae
  filter_upwards with ω
  simp [real_inner_comm (Y ω) u]

private theorem same_centered_law (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → Space d) (g : ∀ i, HasGaussianLaw (X i) P)
    (center : ∀ i, ∫ ω, X i ω ∂P = 0) (C : Endom d) (cov : ∀ i, populationCovariance P (X i) = C)
    (i₀ i : Fin n) : HasLaw (X i) (P.map (X i₀)) P := by
  let μ (j : Fin n) := P.map (X j)
  have gau (j : Fin n) : IsGaussian (μ j) := (g j).isGaussian_map
  have own (j : Fin n) : HasLaw (X j) (μ j) P := ⟨(g j).aemeasurable,rfl⟩
  have cent (j : Fin n) : ∫ z, z ∂(μ j) = 0 := (own j).integral_eq.symm.trans (center j)
  refine ⟨(g i).aemeasurable,?_⟩
  change μ i = μ i₀
  apply IsGaussian.ext_covarianceBilinDual ((cent i).trans (cent i₀).symm)
  ext u v
  obtain ⟨y,rfl⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective u
  rw [← pairing_population (μ i) (cent i), ← pairing_population (μ i₀) (cent i₀),
    population_riesz_apply P (μ i) (own i), population_riesz_apply P (μ i₀) (own i₀),
    cov i, cov i₀]

/-- Original centered Gaussian sampling, operator scale and effective-rank
upper bounds give one event for all leading frames and one simultaneous
probability guarantee with the physical event. -/
theorem archive_coverage_of_gaussian_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → Space d) (hn : 0 < n) (meas : ∀ i, Measurable (X i))
    (g : ∀ i, HasGaussianLaw (X i) P) (center : ∀ i, ∫ ω, X i ω ∂P = 0)
    (ind : iIndepFun X P) (C : Endom d)
    (cov : ∀ i (u v : Space d), ⟪v,C u⟫ =
      covariance (fun ω => ⟪u,X i ω⟫) (fun ω => ⟪v,X i ω⟫) P)
    {K S R α β ξ : ℝ} (hK : 0 ≤ K) (tail : GaussianCovarianceTail P X K)
    (scale : ‖C‖ ≤ S)
    (rank : (∫ ω, ‖X ⟨0,hn⟩ ω‖ ∂P)^2/‖C‖ ≤ R)
    (hα : α ∈ Ioo 0 1) (hξ : 0 < ξ)
    (radius : K*S*fourTerms n R (max 1 (-log α)) ≤ ξ)
    {B : Set Ω} (hm : MeasurableSet B) (phys : 1-β ≤ P.real B) :
    let A := {ω | ‖sampleCovariance X ω-C‖ ≤ ξ}
    let G := A ∩ B
    MeasurableSet A ∧ 1-α ≤ P.real A ∧
      (∀ ω ∈ A, ∀ v a, OrderedFrame C v a → ∀ (k : Fin d) (M : ℝ) (x : Space d),
        x ∈ leadingSpan v k → ‖x‖ ≤ M → x ∈ covarianceClass (sampleCovariance X ω) k ξ M) ∧
      MeasurableSet G ∧ max 0 (1-α-β) ≤ P.real G ∧
        ∀ ω ∈ G, Reporting.allRecoveryBounds C (sampleCovariance X ω) ξ := by
  intro A G
  let i : Fin n := ⟨0,hn⟩
  let μ := P.map (X i)
  have : IsGaussian μ := (g i).isGaussian_map
  have pop (j) := centered_population_eq P (g j) (center j) C (cov j)
  have law (j) : HasLaw (X j) μ P := same_centered_law P X g center C pop i j
  have cent : (∫ y, y ∂μ) = 0 := (law i).integral_eq.symm.trans (center i)
  have cpos : C.IsPositive := pop i ▸ populationCovariance_positive P (g i).memLp_two
  have sn : ‖population μ‖ = ‖C‖ := (population_riesz_norm P μ (law i)).trans (congrArg norm (pop i))
  have en (ω) : ‖empirical (fun j => X j ω)-population μ‖ = ‖sampleCovariance X ω-C‖ := by
    rw [error_riesz_norm P μ (law i) X ω,pop i]
  have mr : effectiveRank μ ≤ R := by
    have eq := (law i).integral_comp (f := fun x : Space d => ‖x‖) continuous_norm.aestronglyMeasurable
    rw [effectiveRank, sn, ←eq]
    exact rank
  have mma : MeasurableSet A := measurableSet_le
    ((Continuous.measurable (f := fun D : Endom d => ‖D-C‖) (by fun_prop)).comp
      (sampleCovariance_measurable X meas)) measurable_const
  have pa : 1-α ≤ P.real A := by
    by_cases z : population μ = 0
    · have h := empirical_ae_eq_of_population_zero μ cent z X law
      have ha : ∀ᵐ ω ∂P, ω ∈ A := by
        filter_upwards [h] with ω hω
        change ‖sampleCovariance X ω-C‖ ≤ ξ
        rw [←en ω]
        change empirical (fun j => X j ω) = population μ at hω
        have zero : population μ - population μ = 0 := by
          apply ContinuousLinearMap.ext
          intro v
          change population μ v - population μ v = 0
          exact sub_self _
        rw [hω, zero, ContinuousLinearMap.opNorm_zero]
        exact hξ.le
      have full : A =ᵐ[P] Set.univ := ae_eq_univ.mpr ha
      rw [measureReal_congr full,probReal_univ]
      linarith only [hα.1]
    let t := max 1 (-log α)
    have hc := tail μ cent z hn law ind t (le_max_left _ _)
    have form : fourTerms n (effectiveRank μ) t ≤ fourTerms n R t := by
      unfold fourTerms
      gcongr
    have kn : 0 ≤ K*‖population μ‖ := mul_nonneg hK (population μ).opNorm_nonneg
    have f0 : 0 ≤ fourTerms n R t :=
      (sqrt_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have upper := (mul_le_mul_of_nonneg_left form kn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sn.le.trans scale) hK) f0)
    apply (sub_le_sub_left (confidence_time hα.1) 1).trans (hc.trans (measureReal_mono ?_))
    intro ω hω
    change ‖sampleCovariance X ω-C‖ ≤ ξ
    rw [←en]
    exact hω.trans (upper.trans radius)
  refine ⟨mma,pa,?_,Reporting.archive_simultaneous P C _ cpos (sampleCovariance_positive X)
    (sampleCovariance_measurable X meas) hξ hm phys pa⟩
  intro ω hω v a frame k M x span norm
  exact ⟨norm,C,cpos,(norm_sub_rev C (sampleCovariance X ω)).le.trans hω,
    v,a,frame,(mem_leadingSpan_iff frame.1 k x).mp span⟩

end Paper.GaussianArchive
