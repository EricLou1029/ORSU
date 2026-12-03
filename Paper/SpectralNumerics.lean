import Paper.CauchyGaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two numerical spectral recovery constants stated before Corollary 10.3. -/
noncomputable section
namespace Paper.GaussianClip
open Real

theorem spectral_numeric_bounds :
    2*√5*√(2+(psi 1)^2)=2*√15 ∧ 2*√5*√(2+(psi 10)^2)<37.63 := by
  have Kpos : 0<K₀ := by unfold K₀; positivity
  have K : K₀≤276 := by
    have r : √195 ≤ 13.965 := (Real.sqrt_le_iff).mpr (by norm_num)
    calc K₀ ≤ (2*3.141593^2*13.965:ℝ) := by unfold K₀; gcongr; exact pi_lt_d6.le
         _ ≤ 276 := by norm_num
  have exp₁ : 13*π<exp 3.71 := by
    have t := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤3.71) 15
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    linarith [pi_lt_d6]
  have slog : log (π*((10:ℝ)+3))≤3.71 := (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith)
  have sp : 0≤spectralFactor 10 := by
    have l := Real.log_nonneg (by nlinarith [pi_gt_three] : (1:ℝ)≤π*(10+3))
    dsimp [spectralFactor]; linarith
  have spec : spectralFactor 10≤8.42 := by dsimp [spectralFactor]; linarith
  have x13 : (2.71828:ℝ)^13≤exp 13 := by
    simpa only [←Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using pow_le_pow_left₀
      (by norm_num : 0≤(2.71828:ℝ)) (by linarith [exp_one_gt_d9] : (2.71828:ℝ)≤exp 1) 13
  have x3 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.3) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at x3
  have x3' : (107987/80000:ℝ)≤exp 0.3 := by convert x3 using 1; norm_num
  have ex : 4^4*276*(8.42:ℝ)≤exp 13.3 := by
    rw [show (13.3:ℝ)=13+0.3 by norm_num,Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul x13 x3' (by norm_num) (exp_pos _).le)
  have arg : 4^4*K₀*spectralFactor 10≤exp 13.3 := le_trans (by gcongr) ex
  have l : log (4^4*K₀*spectralFactor 10)≤13.3 := by
    rcases sp.eq_or_lt with z|pos
    · simp [←z]; norm_num
    · exact (Real.log_le_iff_le_exp (by positivity)).mpr arg
  have u : √(log (4^4*K₀*spectralFactor 10)) ≤ 3.647 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  have ps : 0≤psi 10 := le_min (by norm_num) (by positivity)
  have pu : psi 10 ≤ 8.294 := (min_le_right ..).trans (by linarith)
  have one : psi 1=1 := min_eq_left (by linarith [sqrt_nonneg (log (4^4*K₀*spectralFactor 1))])
  constructor
  · rw [one]; norm_num only [one_pow,show (2:ℝ)+1=3 by norm_num]
    rw [mul_assoc,←Real.sqrt_mul (by norm_num)]; norm_num
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    nlinarith [(sq_le_sq₀ ps (by norm_num : (0:ℝ)≤8.294)).mpr pu]
end Paper.GaussianClip
