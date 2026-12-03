import Paper.GaussianExcess
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The explicit logarithmic clipping threshold and the numerical extension coefficient. -/
noncomputable section
namespace Paper.Codimension
def threshold (d : ℕ) : ℝ := 2 * Real.sqrt (Real.log (4*((d:ℝ)+1)))
def tailScale (d : ℕ) : ℝ := (4*((d:ℝ)+1))⁻¹

theorem tailScale_pos (d : ℕ) : 0 < tailScale d := by unfold tailScale; positivity
theorem threshold_pos (d : ℕ) : 0 < threshold d := by
  unfold threshold
  have h : (1:ℝ)<4*((d:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos h))

theorem gaussian_tail_scale (d : ℕ) : Real.exp (-(threshold d)^2/2)=(tailScale d)^2 := by
  let a := 4*((d:ℝ)+1)
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hlog : 0 ≤ Real.log a := Real.log_nonneg ha
  change Real.exp (-(2*Real.sqrt (Real.log a))^2/2)=(a⁻¹)^2
  rw [mul_pow,Real.sq_sqrt hlog]
  rw [show -((2:ℝ)^2*Real.log a)/2 = -(Real.log a+Real.log a) by ring,
    Real.exp_neg,Real.exp_add,Real.exp_log (zero_lt_one.trans_le ha)]
  simp [mul_inv_rev,pow_two]

theorem codimension_bound {β R : ℝ} (d : ℕ) (hb : 0 ≤ β) (hR : 0 ≤ R)
    (h : β ≤ R*threshold d + (R+β)*((d:ℝ)*tailScale d) + β*tailScale d) :
    β ≤ 4*Real.sqrt (1+Real.log ((d:ℝ)+1))*R := by
  let a := (d:ℝ)+1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have c : a*tailScale d=1/4 := by dsimp [a,tailScale]; field_simp
  have dc : (d:ℝ)*tailScale d ≤ 1/4 := by
    change ((d:ℝ)+1)*tailScale d=1/4 at c
    linarith only [tailScale_pos d,c]
  have hβ : β ≤ (4/3:ℝ)*(threshold d+1/4)*R := by
    change ((d:ℝ)+1)*tailScale d=1/4 at c
    nlinarith only [h,congrArg (β*·) c,mul_le_mul_of_nonneg_left dc hR]
  have hlog := Real.log_nonneg ha
  have hl4 : Real.log 4 ≤ 3/2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hcut : threshold d ≤ (5/2:ℝ)*Real.sqrt (1+Real.log a) := by
    have eq : Real.log (4*a)=Real.log 4+Real.log a := Real.log_mul (by norm_num) (by positivity)
    have h1 : 0 ≤ Real.log (4*a) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ 1+Real.log a := by linarith
    change 2*Real.sqrt (Real.log (4*a)) ≤ _
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt h1,Real.sq_sqrt h2,eq]
    nlinarith only [hl4,hlog]
  have s1 : 1 ≤ Real.sqrt (1+Real.log a) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  apply hβ.trans
  apply mul_le_mul_of_nonneg_right _ hR
  change (4/3:ℝ)*(threshold d+1/4) ≤ 4*Real.sqrt (1+Real.log a)
  linarith only [hcut,s1]
end Paper.Codimension
