import Paper.GaussianClip
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.HasLaw

/-! The fixed-direction Gaussian sample covariance deviation. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-- Exact MGF of a centered square of a standard real Gaussian, on its
full finite domain. -/
theorem standard_square_mgf {t : ℝ} (ht : t < 1/2) :
    mgf (fun x : ℝ => x^2 - 1) (gaussianReal 0 1) t = exp (-t) / √(1-2*t) := by
  have bpos : 0 < 1/2 - t := by linarith
  rw [mgf, integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  change (∫ x : ℝ, GaussianClip.pdf x * exp (t * (x^2-1))) = _
  have simplify (x : ℝ) : GaussianClip.pdf x * exp (t * (x^2-1)) =
      (exp (-t) * (√(2*π))⁻¹) * exp (-(1/2-t) * x^2) := by
    rw [GaussianClip.pdf_eq, mul_assoc, ← exp_add]
    calc _ = (√(2*π))⁻¹ * exp (-t + (-(1/2-t)*x^2)) := by congr 2; ring
         _ = _ := by rw [exp_add]; ring
  simp_rw [simplify]
  rw [integral_const_mul, integral_gaussian]
  have roots : (√(2*π))⁻¹ * √(π/(1/2-t)) = (√(1-2*t))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp [Real.pi_ne_zero, bpos.ne', show 1-2*t ≠ 0 by linarith]
  rw [mul_assoc, roots, div_eq_mul_inv]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}

/-- Sum of N centered squares, using the true mean zero and true variance one. -/
def chiStatistic (Z : Fin N → Ω → ℝ) : Ω → ℝ := ∑ i, fun ω => (Z i ω)^2 - 1

omit [IsProbabilityMeasure μ] in
theorem chi_mgf (Z : Fin N → Ω → ℝ) (indep : iIndepFun Z μ)
    (laws : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) {t : ℝ} (ht : t < 1/2) :
    mgf (chiStatistic Z) μ t = (exp (-t) / √(1-2*t))^N := by
  let q := fun x : ℝ => x^2 - 1
  have qm : Measurable q := by dsimp [q]; fun_prop
  have ind := indep.comp (fun _ => q) (fun _ => qm)
  change mgf (∑ i, q ∘ Z i) μ t = _
  rw [ind.mgf_sum₀ (fun i => qm.comp_aemeasurable (laws i).aemeasurable) Finset.univ]
  have one (i : Fin N) : mgf (q ∘ Z i) μ t = exp (-t)/√(1-2*t) := by
    apply Eq.trans _ (standard_square_mgf ht)
    exact (laws i).integral_comp (f := fun x => exp (t*q x)) (by dsimp [q]; fun_prop)
  simp only [one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [IsProbabilityMeasure μ] in
private theorem chi_integrable (Z : Fin N → Ω → ℝ) (indep : iIndepFun Z μ)
    (laws : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) {t : ℝ} (ht : t < 1/2) :
    Integrable (fun ω => exp (t * chiStatistic Z ω)) μ := by
  by_contra h
  have eq := chi_mgf Z indep laws ht
  rw [mgf, integral_undef h] at eq
  have pos : 0 < 1-2*t := by linarith
  exact (ne_of_gt (pow_pos (div_pos (exp_pos _) (sqrt_pos.mpr pos)) _)) eq.symm

private theorem optimized_exponent (N : ℕ) {s : ℝ} (hs : 0 < 1+s) :
    let t := s/(2*(1+s))
    exp (-t*((N:ℝ)*s)) * (exp (-t)/√(1-2*t))^N =
      exp ((N:ℝ)/2*(log (1+s)-s)) := by
  intro t
  have eq : 1-2*t = (1+s)⁻¹ := by dsimp [t]; field_simp; ring
  rw [eq, sqrt_inv, div_inv_eq_mul]
  have root : √(1+s) = exp (log (1+s)/2) := by rw [exp_half, exp_log hs]
  rw [root, ← exp_add, ← exp_nat_mul, ← exp_add]
  congr 1
  dsimp [t]; field_simp; ring

/-- Optimized upper and lower Chernoff bounds for centered chi-square, written
as a signed relative deviation from the mean. -/
theorem chi_relative_tails (Z : Fin N → Ω → ℝ) (indep : iIndepFun Z μ)
    (laws : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) {s : ℝ} (hs : -1 < s) :
    (0 ≤ s → μ.real {ω | (N:ℝ)*s ≤ chiStatistic Z ω} ≤
      exp ((N:ℝ)/2 * (log (1+s)-s))) ∧
    (s ≤ 0 → μ.real {ω | chiStatistic Z ω ≤ (N:ℝ)*s} ≤
      exp ((N:ℝ)/2 * (log (1+s)-s))) := by
  let t := s/(2*(1+s))
  have h : 0 < 1+s := by linarith
  have den : 0 < 2*(1+s) := by positivity
  have ht : t < 1/2 := (div_lt_iff₀ den).mpr (by linarith)
  have integ := chi_integrable Z indep laws ht
  have value : exp (-t*((N:ℝ)*s)) * mgf (chiStatistic Z) μ t =
      exp ((N:ℝ)/2 * (log (1+s)-s)) := by
    rw [chi_mgf Z indep laws ht]; exact optimized_exponent N h
  constructor
  · intro sign
    exact (measure_ge_le_exp_mul_mgf ((N:ℝ)*s) (div_nonneg sign den.le) integ).trans_eq value
  · intro sign
    exact (measure_le_le_exp_mul_mgf ((N:ℝ)*s) (div_nonpos_of_nonpos_of_nonneg sign den.le) integ).trans_eq value

end Paper.KLCovariance
