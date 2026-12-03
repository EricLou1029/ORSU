import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dimension constants of (rec:extension-bound) and Appendix H. -/
noncomputable section
namespace Paper
open Real

def sphericalConstant (p : ℕ) : ℝ :=
  p * Gamma ((p:ℝ)/2) / (sqrt π * Gamma (((p:ℝ)+1)/2))

theorem sphericalConstant_pos {p : ℕ} (hp : 0 < p) : 0 < sphericalConstant p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  unfold sphericalConstant
  exact div_pos (mul_pos hp' (Gamma_pos_of_pos (by positivity)))
    (mul_pos (sqrt_pos.2 pi_pos) (Gamma_pos_of_pos (by positivity)))

theorem sphericalConstant_one : sphericalConstant 1 = 1 := by
  norm_num [sphericalConstant,Gamma_one_half_eq, Gamma_one, (sqrt_pos.2 pi_pos).ne']

theorem sphericalConstant_two : sphericalConstant 2 = 4/π := by
  have hΓ : Gamma (3/2) = (1/2)*sqrt π := by
    rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num,Gamma_add_one (s := 1/2) (by norm_num),Gamma_one_half_eq]
  norm_num [sphericalConstant, hΓ, Gamma_one]
  field_simp
  nlinarith [sq_sqrt pi_pos.le]

theorem sphericalConstant_step {p : ℕ} (hp : 0 < p) :
    sphericalConstant (p+2) = ((p:ℝ)+2)/((p:ℝ)+1) * sphericalConstant p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  unfold sphericalConstant
  push_cast
  rw [show ((p:ℝ)+2)/2=(p:ℝ)/2+1 by ring,
    show ((p:ℝ)+2+1)/2=((p:ℝ)+1)/2+1 by ring,
    Gamma_add_one (s := (p:ℝ)/2) (by positivity),Gamma_add_one (s := ((p:ℝ)+1)/2) (by positivity)]
  field_simp

/-- The last inequality of (rec:extension-bound), with the stated gamma constant. -/
theorem sphericalConstant_le_sqrt (p : ℕ) (hp : 0 < p) : sphericalConstant p ≤ sqrt p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    match p with
    | 0 => omega
    | 1 => simp [sphericalConstant_one]
    | 2 =>
      rw [sphericalConstant_two]
      have hs : (4:ℝ)/π ≤ 4/3 := by gcongr; exact pi_gt_three.le
      refine hs.trans ((le_sqrt (by norm_num : (0:ℝ) ≤ 4/3) (by norm_num : (0:ℝ) ≤ 2)).mpr ?_)
      norm_num
    | n+3 =>
      let a : ℝ := n+1
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have ha1 : 0 < a+1 := by linarith
      have hh := ih (n+1) (by omega) (by omega)
      rw [show n+3 = (n+1)+2 by omega, sphericalConstant_step (by omega)]
      push_cast at *
      change (a+2)/(a+1)*sphericalConstant (n+1) ≤ sqrt (a+2)
      have hmul : (a+2)/(a+1)*sphericalConstant (n+1) ≤ (a+2)/(a+1)*sqrt a :=
        mul_le_mul_of_nonneg_left hh (div_nonneg (by linarith) ha1.le)
      apply hmul.trans
      rw [show (a+2)/(a+1)*sqrt a = (a+2)*sqrt a/(a+1) by ring,
        div_le_iff₀ ha1]
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt (by linarith)]
      nlinarith [sq_nonneg a]
theorem gamma_midpoint_square {x : ℝ} (hx : 0 < x) :
    Gamma (x+1/2)^2 ≤ x * Gamma x ^ 2 := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := x) (t := x+1) (a := 1/2) (b := 1/2) hx (by positivity)
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (1/2:ℝ)*x+1/2*(x+1)=x+1/2 by ring,
    ← sqrt_eq_rpow, ← sqrt_eq_rpow] at h
  have hsq := (sq_le_sq₀ (Gamma_pos_of_pos (show 0<x+1/2 by positivity)).le
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mpr h
  rw [mul_pow,sq_sqrt (Gamma_pos_of_pos hx).le,
    sq_sqrt (Gamma_pos_of_pos (show 0<x+1 by positivity)).le,Gamma_add_one hx.ne'] at hsq
  nlinarith only [hsq]

/-- Cauchy–Schwarz in the gamma integral in the cube lower bound, Appendix H. -/
theorem sphericalConstant_sq_lower {p : ℕ} (hp : 0 < p) :
    2 * (p:ℝ) / π ≤ sphericalConstant p ^ 2 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 := gamma_midpoint_square (x := (p:ℝ)/2) (by positivity)
  rw [show (p:ℝ)/2+1/2=((p:ℝ)+1)/2 by ring] at h1
  have gam := Gamma_pos_of_pos (show 0 < ((p:ℝ)+1)/2 by positivity)
  unfold sphericalConstant
  rw [div_pow,mul_pow,mul_pow,sq_sqrt pi_pos.le]
  apply (le_div_iff₀ (mul_pos pi_pos (sq_pos_of_pos gam))).mpr
  rw [div_mul_eq_mul_div]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hp'.le]

/-- The spherical-to-Jung factor in the same lower bound, with jₚ explicit. -/
theorem sphericalConstant_div_jung_lower {p : ℕ} (hp : 0 < p) :
    sqrt (((p:ℝ)+1)/π) ≤ sphericalConstant p / sqrt (2*(p:ℝ)/((p:ℝ)+1)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hpi : 0 < π := pi_pos
  have hdiv : 0 < 2*(p:ℝ)/((p:ℝ)+1) := by positivity
  rw [le_div_iff₀ (sqrt_pos.2 hdiv)]
  apply (sq_le_sq₀ (by positivity) (sphericalConstant_pos hp).le).mp
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt hdiv.le]
  have he : (((p:ℝ)+1)/π) * (2*p/((p:ℝ)+1)) = 2*p/π := by field_simp
  rw [he]
  exact sphericalConstant_sq_lower hp

end Paper
