import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.HasLaw

/-! The law and expected norm of a deterministic linear combination of
independent copies of a centered Gaussian random variable in a Banach space. -/

noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]

private theorem charFunDual_centered_smul (μ : Measure E) [IsGaussian μ]
    (center : ∫ x, x ∂μ = 0) (a : ℝ) (u : StrongDual ℝ E) :
    charFunDual (μ.map (fun x : E => a • x)) u =
      Complex.exp (((a ^ 2 : ℝ) : ℂ) * (-(covarianceBilinDual μ u u : ℂ) / 2)) := by
  let S := a • ContinuousLinearMap.id ℝ E
  change charFunDual (μ.map S) u = _
  have hcomp : u.comp S = a • u := by ext x; simp [S]
  rw [charFunDual_map, hcomp, IsGaussian.charFunDual_eq']
  change Complex.exp (((a • u) (∫ x, x ∂μ) : ℝ) * Complex.I - _) = _
  rw [center, map_zero]
  congr 1
  simp [map_smul, smul_eq_mul]
  ring

/-- A weighted sum of independent copies of a centered Banach-valued Gaussian
has the law of one copy scaled by the Euclidean norm of the weight vector. -/
theorem weighted_sum_hasLaw {n : ℕ} (μ : Measure E) [IsGaussian μ]
    (center : ∫ x, x ∂μ = 0) {P : Measure Ω} [IsProbabilityMeasure P] (Y : Fin n → Ω → E)
    (law : ∀ i, HasLaw (Y i) μ P) (indep : iIndepFun Y P) (g : Fin n → ℝ) :
    HasLaw (fun ω => ∑ i, g i • Y i ω)
      (μ.map (fun x : E => Real.sqrt (∑ i, (g i)^2) • x)) P := by
  let W (i : Fin n) (ω : Ω) := g i • Y i ω
  have hm (i) : AEMeasurable (W i) P := (law i).aemeasurable.const_smul (g i)
  have hi : iIndepFun W P := indep.comp (fun i (x : E) => g i • x) (by intro i; fun_prop)
  have hsum : AEMeasurable (fun ω => ∑ i, W i ω) P := by fun_prop
  refine ⟨hsum, ?_⟩
  change P.map (fun ω => ∑ i, W i ω) = _
  have hmap (i) : P.map (W i) = μ.map (fun x : E => g i • x) := by
    have hs : HasLaw (fun x : E => g i • x) (μ.map (fun x : E => g i • x)) μ :=
      ⟨by fun_prop, rfl⟩
    exact (hs.comp (law i)).map_eq
  let := Measure.isProbabilityMeasure_map hsum
  apply Measure.ext_of_charFunDual
  ext u
  rw [iIndepFun.charFunDual_map_fun_sum_eq_prod hm hi, Finset.prod_apply]
  simp_rw [hmap, charFunDual_centered_smul μ center]
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (g i))]

/-- Expected norm of the weighted sum, on the original sampling space. -/
theorem weighted_sum_norm_integral {n : ℕ} (μ : Measure E) [IsGaussian μ]
    (center : ∫ x, x ∂μ = 0) {P : Measure Ω} [IsProbabilityMeasure P] (Y : Fin n → Ω → E)
    (law : ∀ i, HasLaw (Y i) μ P) (indep : iIndepFun Y P) (g : Fin n → ℝ) :
    (∫ ω, ‖∑ i, g i • Y i ω‖ ∂P) = Real.sqrt (∑ i, (g i)^2) * ∫ x, ‖x‖ ∂μ := by
  have h := weighted_sum_hasLaw μ center Y law indep g
  have he := h.integral_comp (f := fun x : E => ‖x‖) continuous_norm.aestronglyMeasurable
  change (∫ ω, ‖∑ i, g i • Y i ω‖ ∂P) = _ at he
  rw [he, integral_map (by fun_prop) continuous_norm.aestronglyMeasurable]
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact integral_const_mul _ _

end Paper.KLCovariance
