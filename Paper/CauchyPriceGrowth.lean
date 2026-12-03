import Paper.CauchyPriceUpper
import Paper.SpectralPrices

/-! The absolute upper constant in Corollary 11.4 is uniform over all Cauchy symbols. -/
noncomputable section
namespace Paper
open Set ScalarPrice ExactLifts Threshold SpectralRecovery GaussianClip Real
open scoped ENNReal
variable {s r p : ℕ}

theorem cauchy_price_growth (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (hp : 0<p) :
    let B := Threshold.cauchy g a
    targetAllNoisePrice p (schurPrior B) ≤
      ENNReal.ofReal (priceConstant*√(min (p:ℝ) (growth ‖schurMultiplier B‖))) := by
  intro B
  let q := ‖schurMultiplier B‖
  have q1 : 1≤q := one_le_multiplier B i₀ (fun j => by simp [B,Threshold.cauchy,hz,(hg j).ne']) j₀
  apply (cauchy_price_upper_explicit g a hg ha j₀ i₀ hz hp).trans
  apply ENNReal.ofReal_le_ofReal
  have twelve : 12≤priceConstant := le_max_left ..
  rcases le_total (p:ℝ) (growth q) with l|l
  · rw [min_eq_left l]
    exact (min_le_left ..).trans (le_mul_of_one_le_left (sqrt_nonneg _) (by linarith))
  · rw [min_eq_right l]
    apply (min_le_right ..).trans
    have b := factor_le_growth (ε:=1) q1
    norm_num at b
    have h : 1≤2*√5 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤5),sqrt_nonneg 5,sq_nonneg (√5-1)]
    exact (le_mul_of_one_le_left (sqrt_nonneg _) h).trans b
end Paper
