import Paper.CauchyGaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Certified constants for the Appendix F moment decoder. -/
noncomputable section
namespace Paper.GaussianClip
open Real

def jointThreshold (q : ℝ) := 2*√(log (9*(1+4^4*K₀*spectralFactor q)))

def jointMultiplier (q : ℝ) := 3*√(1+(1+jointThreshold q)^2)

private theorem exp_split (n : ℕ) (t : ℝ) (ht : 0≤t) :
    (2.71828:ℝ)^n*(∑ i ∈ Finset.range 9,t^i/i.factorial)≤exp (n+t) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.71828)
    (by linarith [exp_one_gt_d9] : (2.71828:ℝ)≤exp 1) n
  rw [←Real.exp_nat_mul,mul_one] at h
  rw [Real.exp_add]
  exact mul_le_mul h (Real.sum_le_exp_of_nonneg ht 9) (Finset.sum_nonneg fun i _ => by positivity) (exp_pos _).le

private theorem joint_number {q L z t u : ℝ} (hq : 0≤q) (ht : 0≤t) (hu : 0≤u)
    (hl : 3.141593*(q+3)≤exp L) (hz : 9*(1+4^4*276*(1+2*L))≤exp z)
    (rt : z≤t^2) (fin : 9*(1+(1+2*t)^2)≤u^2) : jointMultiplier q≤u := by
  have hπ : 1≤π*(q+3) := by nlinarith [mul_nonneg pi_pos.le hq,pi_gt_three]
  have hpos := zero_lt_one.trans_le hπ
  have ls : log (π*(q+3))≤L := (log_le_iff_le_exp hpos).mpr
    ((mul_le_mul_of_nonneg_right pi_lt_d6.le (by linarith)).trans hl)
  have aspec : 0≤spectralFactor q := by dsimp [spectralFactor]; linarith [log_nonneg hπ]
  have K : K₀≤276 := by
    have r : √195 ≤ 13.965 := (Real.sqrt_le_iff).mpr (by norm_num)
    calc K₀ ≤ (2*3.141593^2*13.965:ℝ) := by unfold K₀; gcongr; exact pi_lt_d6.le
         _ ≤ 276 := by norm_num
  have kp := zero_le_one.trans one_le_K₀
  have sa : spectralFactor q≤1+2*L := by dsimp [spectralFactor]; linarith
  have arg : 9*(1+4^4*K₀*spectralFactor q)≤exp z := le_trans (by gcongr) hz
  have tt : √(log (9*(1+4^4*K₀*spectralFactor q)))≤t :=
    sqrt_le_iff.mpr ⟨ht,((log_le_iff_le_exp (by positivity)).mpr arg).trans rt⟩
  have lo : 0≤1+jointThreshold q := by unfold jointThreshold; positivity
  have hi : 1+jointThreshold q≤1+2*t := by unfold jointThreshold; linarith
  have hsq := (sq_le_sq₀ lo (by positivity : 0≤1+2*t)).mpr hi
  apply (sq_le_sq₀ (by unfold jointMultiplier; positivity) hu).mp
  unfold jointMultiplier
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith

theorem joint_numerical_constants :
    jointMultiplier 10 ≤ 26.79 ∧ jointMultiplier 100 ≤ 27.09 ∧
    jointMultiplier 1000 ≤ 27.32 ∧ jointMultiplier 1000000 ≤ 27.76 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply joint_number (L:=3.71) (z:=15.494) (t:=3.9363) (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
    · have h := exp_split 3 0.710 (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
      linarith only [h]
    · have h := exp_split 15 0.494 (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
      linarith only [h]
  · apply joint_number (L:=5.78) (z:=15.894) (t:=3.9868) (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
    · have h := exp_split 5 0.780 (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
      linarith only [h]
    · have h := exp_split 15 0.894 (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
      linarith only [h]
  · apply joint_number (L:=8.056) (z:=16.203) (t:=4.0253) (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
    · have h := exp_split 8 0.056 (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
      linarith only [h]
    · have h := exp_split 16 0.203 (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
      linarith only [h]
  · apply joint_number (L:=14.961) (z:=16.795) (t:=4.0982) (by norm_num) (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
    · have h := exp_split 14 0.961 (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
      linarith only [h]
    · have h := exp_split 16 0.795 (by norm_num)
      norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
      linarith only [h]
end Paper.GaussianClip

