import Paper.GaussianClip
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! First absolute moments of the real Gaussian projections in effective rank. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

theorem standard_abs_moment : (∫ x : ℝ, |x| ∂gaussianReal 0 1) = 2 / √(2*π) := by
  let f := fun x : ℝ => GaussianClip.pdf x * |x|
  have hi : Integrable f := by
    simpa [f, GaussianClip.pdf, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      using (GaussianClip.integrable_pdf_pow 1).norm
  have flip (x) : f (-x) = f x := by simp [f, GaussianClip.pdf_eq]
  have en : ∫ x in Iic (0:ℝ), f x = ∫ x in Ioi (0:ℝ), f x := by
    calc _ = ∫ x in Ioi (0:ℝ), f (-x) := by simp
         _ = _ := by simp_rw [flip]
  have half := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=1) (b:=1/2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.rpow_two] at half
  have pos : ∫ x in Ioi (0:ℝ), f x = (√(2*π))⁻¹ := by
    calc _ = ∫ x in Ioi (0:ℝ), (√(2*π))⁻¹ * (x * exp (-(1/2)*x^2)) := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro x hx; simp only [f, GaussianClip.pdf_eq, abs_of_pos (mem_Ioi.mp hx)]; ring
         _ = _ := by simp_rw [neg_mul]; rw [integral_const_mul, half, mul_one]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  change (∫ x, f x) = _
  rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi, en, pos]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem centered_abs_projection (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : StrongDual ℝ E) :
    (∫ x, |u x| ∂μ) = √(variance u μ) * (2 / √(2*π)) := by
  let σ := √(variance u μ)
  have hs : 0 ≤ σ := Real.sqrt_nonneg _
  have hm : (∫ x, u x ∂μ) = 0 := by
    rw [u.integral_comp_id_comm IsGaussian.integrable_id, mean, map_zero]
  have mapLaw : μ.map u = (gaussianReal 0 1).map (fun t : ℝ => σ*t) := by
    rw [IsGaussian.map_eq_gaussianReal, hm, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [σ, Real.sq_sqrt (variance_nonneg _ _), Real.toNNReal_of_nonneg (variance_nonneg _ _)]
  calc (∫ x, |u x| ∂μ) = ∫ t, |t| ∂(μ.map u) := by
            rw [integral_map u.continuous.measurable.aemeasurable (by fun_prop)]
       _ = ∫ t, |σ*t| ∂gaussianReal 0 1 := by
            rw [mapLaw, integral_map (by fun_prop) (by fun_prop)]
       _ = _ := by simp_rw [abs_mul, abs_of_nonneg hs]; rw [integral_const_mul, standard_abs_moment]

end Paper.KLCovariance
