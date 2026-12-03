import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Integer optimization for the multiscale cube construction.
The target/observation ranks and the spectral threshold hold simultaneously
for the same explicit integer, including the endpoint q = 1030. -/

namespace OptimalRecovery
open Real

noncomputable def selectedDimension (p m : ℕ) (q : ℝ) : ℕ :=
  min p (min ⌊logb 3 (logb 2 ((q - 6) / 128))⌋₊ ⌊logb 3 ((m : ℝ) + 1)⌋₊)

private theorem twice_natFloor_ge {x : ℝ} (hx : 1 ≤ x) : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have hp : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hp' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hp
  linarith [Nat.lt_floor_add_one x]

/-- Appendix H, integer choice of dimension, including (lower:dimension-inversion). -/
theorem lower_dimension_inversion {p m : ℕ} {q : ℝ} (hp : 1 ≤ p) (hm : 2 ≤ m)
    (hq : 1030 ≤ q) :
    let s := selectedDimension p m q
    1 ≤ s ∧ s ≤ p ∧ 3^s - s ≤ m ∧ 128 * (2 : ℝ)^(3^s : ℕ) + 6 ≤ q ∧
    min (p : ℝ) (min (1 + log ((m : ℝ) + 1)) (1 + log (log (exp 1 + q)))) ≤ 8 * (s : ℝ) := by
  let v := (q - 6)/128
  let u := logb 2 v
  let x := logb 3 u
  let y := logb 3 ((m:ℝ) + 1)
  let s := selectedDimension p m q
  have h3 : (1:ℝ) < 3 := by norm_num
  have h2 : (1:ℝ) < 2 := by norm_num
  have hv : (8:ℝ) ≤ v := by dsimp [v]; linarith
  have hvp : 0 < v := by linarith
  have hu : 3 ≤ u := by
    apply (le_logb_iff_rpow_le h2 hvp).2
    norm_num
    exact hv
  have hup : 0 < u := by linarith
  have hx : 1 ≤ x := (le_logb_iff_rpow_le h3 hup).2 (by simpa using hu)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hy : 1 ≤ y := (le_logb_iff_rpow_le h3 (by positivity : (0:ℝ) < m+1)).2 (by simpa using (show (3:ℝ) ≤ m+1 by linarith))
  have hs : 1 ≤ s := le_min hp (le_min (Nat.floor_pos.mpr hx) (Nat.floor_pos.mpr hy))
  have hsx : (s :ℝ) ≤ x := (Nat.cast_le.mpr ((min_le_right _ _).trans (min_le_left _ _))).trans (Nat.floor_le (by linarith))
  have hsy : (s :ℝ) ≤ y := (Nat.cast_le.mpr ((min_le_right _ _).trans (min_le_right _ _))).trans (Nat.floor_le (by linarith))
  have hrank' : (3:ℝ)^s ≤ m+1 := by
    simpa using (le_logb_iff_rpow_le h3 (by positivity : (0:ℝ) < m+1)).mp hsy
  have hrank : 3^s ≤ m+1 := by exact_mod_cast hrank'
  have hlevel : (3:ℝ)^s ≤ u := by
    simpa using (le_logb_iff_rpow_le h3 hup).mp hsx
  have hspec : (2:ℝ)^(3^s : ℕ) ≤ v := by
    have hlev : ((3^s : ℕ) : ℝ) ≤ u := by exact_mod_cast hlevel
    simpa only [rpow_natCast] using (le_logb_iff_rpow_le h2 hvp).mp hlev
  have hqbound : exp 1 + q ≤ 137*v := by dsimp [v] at *; linarith [exp_one_lt_three]
  have hlog3 : log 3 ≤ 3/2 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have hlog137 : log 137 ≤ 6 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 137) (by norm_num : (137:ℝ) ≤ 2^8)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have hu_id : u * log 2 = log v := by
    dsimp [u,logb]
    exact div_mul_cancel₀ _ (log_pos h2).ne'
  have hx_id : x * log 3 = log u := by
    dsimp [x,logb]
    exact div_mul_cancel₀ _ (log_pos h3).ne'
  have hy_id : y * log 3 = log ((m:ℝ)+1) := by
    dsimp [y,logb]
    exact div_mul_cancel₀ _ (log_pos h3).ne'
  have h1 : log (exp 1 + q) ≤ 3*u := by
    have h := log_le_log (by linarith [exp_pos (1:ℝ)]) hqbound
    rw [log_mul (by norm_num) hvp.ne', ← hu_id] at h
    nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) hup.le]
  have h2' : 1 + log (log (exp 1 + q)) ≤ 4*x := by
    have h := log_le_log (log_pos (by linarith [exp_pos (1:ℝ)])) h1
    rw [log_mul (by norm_num) hup.ne', ← hx_id] at h
    nlinarith [mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ x by linarith)]
  have h3' : 1 + log ((m:ℝ)+1) ≤ 4*y := by
    rw [← hy_id]
    nlinarith [mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ y by linarith)]
  refine ⟨hs,min_le_left _ _,show 3^s-s ≤ m by omega,?_,?_⟩
  · dsimp [v] at hspec
    linarith
  · change _ ≤ 8 * ((min p (min ⌊x⌋₊ ⌊y⌋₊) : ℕ) : ℝ)
    push_cast
    rw [mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ((min_le_left _ _).trans (show (p : ℝ) ≤ 8*p by linarith [Nat.cast_nonneg (α := ℝ) p])) (le_min ?_ ?_)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith [twice_natFloor_ge hx])
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith [twice_natFloor_ge hy])

end OptimalRecovery
