import Paper.Threshold
/-! Scaling the exponential kernel factors on each geometric interval. -/
noncomputable section
namespace Paper.Threshold

def scale (R S : ℤ) := Real.sqrt (2*(2:ℝ)^R*(2:ℝ)^S)

theorem scale_pos (R S : ℤ) : 0<scale R S := by unfold scale; positivity

theorem scale_comm (R S : ℤ) : scale R S=scale S R := by unfold scale; congr 1; ring

private theorem four (R : ℤ) : (4:ℝ)^R=((2:ℝ)^R)^2 := by
  rw [sq,←mul_zpow]; norm_num

/-- Exact symmetric rescaling makes both squared Hilbert-factor norm budgets
bounded by 2 to the negative level separation. -/
theorem scale_bounds {x : ℝ} (hx : 0<x) (S : ℤ) :
    (scale (level x) S)^2*(2*x)⁻¹≤(2:ℝ)^(S-level x) ∧
      (x/scale (level x) S)^2*(2*x)⁻¹≤(2:ℝ)^(level x-S) := by
  let R := level x
  have hs : (scale R S)^2=2*(2:ℝ)^R*(2:ℝ)^S := Real.sq_sqrt (by positivity)
  have ⟨lo,hi⟩ := level_bounds hx
  change (4:ℝ)^R≤x at lo
  change x<(4:ℝ)^(R+1) at hi
  rw [four] at lo
  rw [zpow_add_one₀ (by norm_num),four] at hi
  change (scale R S)^2*(2*x)⁻¹ ≤ (2:ℝ)^(S-R) ∧ (x/scale R S)^2*(2*x)⁻¹ ≤ (2:ℝ)^(R-S)
  have pr : 0<(2:ℝ)^R := by positivity
  have ps : 0<(2:ℝ)^S := by positivity
  constructor
  · rw [hs,zpow_sub₀ (by norm_num),←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) pr).mpr
    nlinarith only [mul_le_mul_of_nonneg_right lo ps.le]
  · rw [div_pow,hs,zpow_sub₀ (by norm_num)]
    rw [←div_eq_mul_inv,div_div]
    apply (div_le_div_iff₀ (by positivity) ps).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi.le ps.le) hx.le]
end Paper.Threshold
