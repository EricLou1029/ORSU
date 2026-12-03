import Paper.AnalysisCheck
/-! The unrestricted-rank dimension choice and the complementary small spectral range. -/
noncomputable section
namespace OptimalRecovery
open Real

theorem unrestricted_dimension_inversion {p : ℕ} {q : ℝ} (hp : 1≤p) (hq : 1030≤q) :
    ∃ s : ℕ, 1≤s ∧ s≤p ∧ 128*(2:ℝ)^(3^s : ℕ)+6≤q ∧
      min (p:ℝ) (1+log (log (exp 1+q))) ≤ 8*(s:ℝ) := by
  let m := ⌈exp (p:ℝ)⌉₊+2
  have hm : 2≤m := by dsimp [m]; omega
  obtain ⟨pos,le,_,threshold,low⟩ := lower_dimension_inversion hp hm hq
  refine ⟨_,pos,le,threshold,?_⟩
  have e : exp (p:ℝ)≤(m:ℝ)+1 := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil (exp (p:ℝ))]
  have h := log_le_log (exp_pos (p:ℝ)) e
  rw [log_exp] at h
  exact le_trans (le_min (min_le_left ..) (le_min ((min_le_left ..).trans (by linarith)) (min_le_right ..))) low

theorem small_spectral_log {q : ℝ} (h : 1≤q) (upper : q≤1030) :
    1+log (log (exp 1+q)) ≤ 4 := by
  have e : exp 1+q ≤ (2:ℝ)^11 := by norm_num; linarith [exp_one_lt_three]
  have p : 0<exp 1+q := by linarith [exp_pos (1:ℝ)]
  have l := log_le_log p e
  rw [log_pow] at l
  have bd : log (exp 1+q) ≤ 8 := by norm_num at l; linarith [log_two_lt_d9]
  have lp : 0<log (exp 1+q) := log_pos (by linarith [exp_pos (1:ℝ)])
  have z := log_le_log lp bd
  rw [show (8:ℝ)=2^3 by norm_num, log_pow] at z
  norm_num at z; linarith [log_two_lt_d9]
end OptimalRecovery
