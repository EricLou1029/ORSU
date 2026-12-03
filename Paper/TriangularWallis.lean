import Paper.HarmonicFactor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The Wallis integral and its Gaussian majorant in the effective-level estimate. -/
noncomputable section
namespace Paper.Sylvester
open Real MeasureTheory Set

theorem wallis_identity (n : ℕ) :
    ∫ x in (0:ℝ)..π/2, cos x^(2*n) = π/2*toeplitzCoeff n := by
  induction n with
  | zero => simp [toeplitzCoeff]
  | succ n ih =>
    rw [Nat.mul_succ,integral_cos_pow,ih]
    simp only [cos_pi_div_two,sin_pi_div_two,cos_zero,sin_zero,pow_succ,zero_mul,mul_zero,
      sub_zero,zero_div,zero_add]
    push_cast
    field_simp
    linear_combination -coeff_succ n

theorem log_cos_quadratic {x : ℝ} (h₀ : 0≤x) (hπ : x<π/2) : log (cos x) ≤ -x^2/2 := by
  let f := fun y : ℝ => log (cos y)+y^2/2
  have cp {y : ℝ} (hy : y∈Ico 0 (π/2)) : 0<cos y := cos_pos_of_mem_Ioo ⟨by linarith [hy.1,pi_pos],hy.2⟩
  have der (y : ℝ) (hy : y∈Ico 0 (π/2)) : HasDerivAt f (y-tan y) y := by
    have d := ((hasDerivAt_cos y).log (cp hy).ne').add (((hasDerivAt_id y).pow 2).div_const 2)
    convert d using 1 <;> first | rfl | (simp [tan_eq_sin_div_cos]; ring)
  have anti : AntitoneOn f (Ico 0 (π/2)) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico ..)
    (fun y hy => (der y hy).continuousAt.continuousWithinAt)
    (fun y hy => (der y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => sub_nonpos.mpr (le_tan (interior_subset hy).1 (interior_subset hy).2))
  have z := anti (show (0:ℝ)∈Ico 0 (π/2) from ⟨le_rfl,by linarith [pi_pos]⟩) ⟨h₀,hπ⟩ h₀
  simp [f] at z
  linarith

theorem wallis_gaussian_bound {n : ℕ} (hn : 0<n) :
    toeplitzCoeff n = (2/π)*(∫ x in (0:ℝ)..π/2, cos x^(2*n)) ∧
    (2/π)*(∫ x in (0:ℝ)..π/2, cos x^(2*n)) ≤
      (2/π)*(∫ x in Ioi (0:ℝ), exp (-(n:ℝ)*x^2)) ∧
    (2/π)*(∫ x in Ioi (0:ℝ), exp (-(n:ℝ)*x^2)) = 1/√(π*n) := by
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  have eq : (2/π)*(∫ x in Ioi (0:ℝ), exp (-(n:ℝ)*x^2))=1/√(π*n) := by
    rw [integral_gaussian_Ioi,sqrt_div pi_pos.le,sqrt_mul pi_pos.le]
    field_simp
    nlinarith [sq_sqrt pi_pos.le]
  have w : (2/π)*(∫ x in (0:ℝ)..π/2, cos x^(2*n))=toeplitzCoeff n := by
    rw [wallis_identity]; field_simp
  refine ⟨w.symm,?_,eq⟩
  rw [w,eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,one_pow,sq_sqrt (by positivity)]
  exact coeff_sq_le hn

end Paper.Sylvester
