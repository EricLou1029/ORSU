import Paper.HarmonicFactor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A logarithmic upper bound for the tail of the squared Toeplitz
coefficients, with sufficiently small error for the printed numerical bound. -/
noncomputable section
namespace Paper.Sylvester
open Real Finset

private theorem corrected_mono : Monotone (fun i : ℕ => ((i:ℝ)+1/4)*toeplitzCoeff i^2) := by
  apply monotone_nat_of_le_succ
  intro i
  have eq := congrArg (fun r : ℝ => r^2) (coeff_succ i)
  simp only [mul_pow] at eq
  push_cast
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (by positivity : 0<2*((i:ℝ)+1)))).mp
  calc
    _ ≤ ((i:ℝ)+1+1/4)*((2*i+1)^2*toeplitzCoeff i^2) := by nlinarith only [sq_nonneg (toeplitzCoeff i)]
    _ = _ := by rw [←eq]; ring

private theorem coefficient_bound {i : ℕ} (hi : i≤10^9) :
    toeplitzCoeff i^2 ≤ (1.000000001/π)/((i:ℝ)+1/4) := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  refine (corrected_mono hi).trans ?_
  have b := coeff_sq_le (n:=10^9) (by norm_num)
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at b ⊢
  apply (le_div_iff₀ pi_pos).mpr
  have b' := (le_div_iff₀ (mul_pos pi_pos (by norm_num : (0:ℝ)<1000000000))).mp b
  nlinarith only [b']

private theorem reciprocal_log {z : ℝ} (hz : 1/2<z) :
    1/z ≤ log (z+1/2)-log (z-1/2) := by
  have p : 0<z := by linarith
  have lt : 1/(2*z)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := Real.sum_range_le_log_div (show 0≤1/(2*z) by positivity) lt 1
  simp only [sum_range_one,zero_add,pow_one,Nat.cast_zero,mul_zero,div_one] at h
  have eq : (1+1/(2*z))/(1-1/(2*z))=(z+1/2)/(z-1/2) := by
    field_simp
  rw [eq,Real.log_div (by linarith) (by linarith)] at h
  have frac : 1/z=2*(1/(2*z)) := by ring
  linarith

theorem beta_tail (n : ℕ) (hn : 1000≤n) (upper : n≤10^9) :
    beta n ≤ beta 1000+(1.000000001/π)*(log ((n:ℝ)-1/4)-log (1000-1/4)) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have q := coefficient_bound (i:=i) (by omega)
    have hi' : (1000:ℝ) ≤ i := by exact_mod_cast hi
    have h := reciprocal_log (z:=(i:ℝ)+1/4) (by linarith)
    have step := mul_le_mul_of_nonneg_left h (by positivity : 0≤1.000000001/π)
    have eq : beta (i+1)=beta i+toeplitzCoeff i^2 := sum_range_succ _ i
    have lhs : ((i:ℝ)+1/4)+1/2=(i+1:ℝ)-1/4 := by ring
    have rhs : ((i:ℝ)+1/4)-1/2=i-1/4 := by ring
    rw [lhs,rhs] at step
    rw [eq]; push_cast
    rw [mul_one_div] at step
    linarith [ih (by omega)]

theorem beta_tail_numeric (head : beta 1000 < 3.265003081) : beta 500000 < 5.243254 := by
  have b := beta_tail 500000 (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at b
  rw [←Real.log_div (by norm_num) (by norm_num)] at b
  have log_bound : log ((500000-1/4)/(1000-1/4))≤6.2148577 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718281828)
      (by linarith [exp_one_gt_d9] : (2.718281828:ℝ)≤exp 1) 6
    have e := mul_le_mul a (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.2148577) 9)
      (sum_nonneg fun i _ => by positivity) (by positivity)
    rw [←Real.exp_nat_mul,←Real.exp_add] at e
    norm_num [sum_range_succ,Nat.factorial] at e ⊢
    linarith
  have hπ : (3.14159265:ℝ)<π := by linarith [pi_gt_d20]
  have factor : 1.000000001/π ≤ (1.000000001/3.14159265 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπ.le
  have product := mul_le_mul_of_nonneg_left log_bound (by positivity : 0≤1.000000001/π)
  linarith [mul_le_mul_of_nonneg_right factor (by norm_num : (0:ℝ)≤6.2148577)]
end Paper.Sylvester
