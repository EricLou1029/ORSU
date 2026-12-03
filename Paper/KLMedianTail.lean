import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! The deduction of (2.8) from the expectation upper bound in Theorem 4
and the median deviation in Theorem 6 of Koltchinskii and Lounici. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory Real Set

theorem four_term_tail_of_mean_and_median {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (integrable : Integrable Y μ) (nonneg : 0 ≤ᵐ[μ] Y) {s r n m a b : ℝ}
    (hs : 0 ≤ s) (hn : 0 < n) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (median : 1/2 ≤ μ.real {ω | m ≤ Y ω})
    (mean_bound : ∫ ω, Y ω ∂μ ≤ a * s * max (√(r/n)) (r/n))
    (deviation : ∀ t ≥ 1, 1-exp (-t) ≤ μ.real {ω | |Y ω-m| ≤
      b * max (s * max (√(t/n)) (t/n)) (√s * √m * √(t/n))}) :
    ∀ t ≥ 1, 1-exp (-t) ≤ μ.real {ω | Y ω ≤
      (4*a+b+b^2) * s * max (max (√(r/n)) (r/n)) (max (√(t/n)) (t/n))} := by
  intro t ht
  let R := max (√(r/n)) (r/n)
  let T := max (√(t/n)) (t/n)
  let U := max R T
  have markov := mul_meas_ge_le_integral_of_nonneg nonneg integrable m
  have median_le : m ≤ 2*(a*s*R) := by
    linarith only [mul_le_mul_of_nonneg_left median hm, markov, mean_bound]
  have sU : 0 ≤ s*U := mul_nonneg hs <|
    (sqrt_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have mU : m ≤ 2*a*(s*U) := by
    calc m ≤ 2*(a*s*R) := median_le
         _ ≤ 2*(a*s*U) := by dsimp [U]; gcongr; exact le_max_left _ _
         _ = _ := by ring
  have tu : t/n ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have t0 : 0 ≤ t/n := div_nonneg (by linarith) hn.le
  have square : (b*√s*√(t/n))^2 = b^2*s*(t/n) := by
    rw [mul_pow, mul_pow, sq_sqrt hs, sq_sqrt t0]
  have mix : b*(√s*√m*√(t/n)) ≤ m+b^2*(s*U) := by
    have young := sq_nonneg (√m-b*√s*√(t/n))
    rw [sub_sq, square, sq_sqrt hm] at young
    have mono := mul_le_mul_of_nonneg_left tu (mul_nonneg (sq_nonneg b) hs)
    nlinarith only [young, mono, hm, mul_nonneg (sq_nonneg b) sU]
  apply (deviation t ht).trans (measureReal_mono _)
  intro ω hω
  change |Y ω-m| ≤ b * max (s*T) (√s*√m*√(t/n)) at hω
  have upper := (abs_le.mp hω).2
  change Y ω ≤ (4*a+b+b^2)*s*U
  change Y ω - m ≤ b * max (s*T) (√s*√m*√(t/n)) at upper
  rw [mul_max_of_nonneg _ _ hb] at upper
  rcases le_max_iff.mp upper with left | right
  · have bt : b*(s*T) ≤ b*(s*U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hs) hb
    nlinarith only [left, mU, bt, mul_nonneg ha sU, mul_nonneg (sq_nonneg b) sU]
  · nlinarith only [right, mix, mU, mul_nonneg hb sU]

end Paper.KLCovariance
