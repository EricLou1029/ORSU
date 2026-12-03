import Paper.TriangularFactors
import Paper.SphericalConstant

/-! The sharp harmonic majorant of the triangular truncation constant in Lemma 9.1. -/
noncomputable section
namespace Paper.Sylvester
open Real Finset

theorem coeff_mul_gamma (n : ℕ) :
    toeplitzCoeff n * (sqrt π * Gamma ((n:ℝ)+1)) = Gamma ((n:ℝ)+1/2) := by
  induction n with
  | zero => norm_num [toeplitzCoeff,Gamma_one_half_eq]
  | succ n ih =>
    push_cast
    rw [Gamma_add_one (by positivity : (n:ℝ)+1 ≠ 0),
      show (n:ℝ)+1+1/2 = ((n:ℝ)+1/2)+1 by ring,
      Gamma_add_one (by positivity : (n:ℝ)+1/2 ≠ 0),← ih]
    linear_combination (sqrt π * Gamma ((n:ℝ)+1)/2) * coeff_succ n

theorem coeff_sq_le {n : ℕ} (hn : 0 < n) : toeplitzCoeff n^2 ≤ 1/(π*n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg := Paper.gamma_midpoint_square hp
  rw [← coeff_mul_gamma,Gamma_add_one hp.ne'] at hg
  have gp := Gamma_pos_of_pos hp
  have gs := sq_sqrt pi_pos.le
  apply (le_div_iff₀ (mul_pos pi_pos hp)).mpr
  apply (mul_le_mul_iff_left₀ (mul_pos hp (sq_pos_of_pos gp))).mp
  calc toeplitzCoeff n ^ 2 * (π * ↑n) * (↑n * Gamma (↑n) ^ 2) =
      (toeplitzCoeff n * (√π * (↑n * Gamma (↑n))))^2 := by rw [mul_pow,mul_pow,mul_pow,gs]; ring
       _ ≤ _ := by simpa only [one_mul] using hg

/-- h(n) with h(0)=0, in the convention of §8. -/
def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ range n, 1/((i:ℝ)+1)

theorem beta_le_harmonic (k : ℕ) : beta (k+1) ≤ 1+harmonicSum k/π := by
  induction k with
  | zero => norm_num [beta,toeplitzCoeff,harmonicSum]
  | succ n ih =>
    rw [beta,Finset.sum_range_succ,← beta,harmonicSum,Finset.sum_range_succ,← harmonicSum]
    have h := coeff_sq_le (Nat.succ_pos n)
    push_cast at h
    rw [show 1 / (π*((n:ℝ)+1)) = (1/((n:ℝ)+1)) / π by field_simp] at h
    rw [add_div,← add_assoc]
    exact add_le_add ih h

end Paper.Sylvester
