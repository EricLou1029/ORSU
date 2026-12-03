import Paper.CubeNumericalBounds
import Paper.EffectiveLevels

/-! Appendix H. The unrestricted-rank floor choice and sharp padded estimate. -/
noncomputable section
namespace Paper.CubeRecovery
open Real Set ScalarPrice SpectralRecovery
open scoped ENNReal

theorem cube_level_margin {r s d : ℕ} (g : ExactLifts.Vec s) (a : ExactLifts.Vec r)
    (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i) (i₀ : Fin r) (hz : a i₀=0)
    (large : 128*(2:ℝ)^d+6≤‖Threshold.schurMultiplier (Threshold.cauchy g a)‖) :
    128*2^d+2≤Nat.log2 (Threshold.rowCount (Threshold.threshold g a)) := by
  have bound := (Threshold.dyadic_count g a hg ha i₀ hz).2
  exact_mod_cast (by linarith : 128*(2:ℝ)^d+2≤(Nat.log2 (Threshold.rowCount (Threshold.threshold g a)):ℝ))

theorem unrestricted_floor {p : ℕ} {q : ℝ} (hp : 1≤p) (hq : 1030≤q) :
    let s := min p ⌊logb 3 (logb 2 ((q-6)/128))⌋₊
    1≤s ∧ s≤p ∧ 128*(2:ℝ)^(3^s:ℕ)+6≤q ∧ min (p:ℝ) (growth q)≤8*(s:ℝ) := by
  let m := 3^p
  have hm : 2≤m := by
    have bound := Nat.pow_le_pow_right (by decide : 0<3) hp
    simpa [m] using (by omega : 2≤3^p)
  have gm : (p:ℝ)≤logb 3 ((m:ℝ)+1) := by
    apply (le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    simp only [Real.rpow_natCast,m,Nat.cast_pow,Nat.cast_ofNat]; linarith
  have fm : p≤⌊logb 3 ((m:ℝ)+1)⌋₊ := Nat.le_floor gm
  have same : OptimalRecovery.selectedDimension p m q = min p ⌊logb 3 (logb 2 ((q-6)/128))⌋₊ := by
    dsimp [OptimalRecovery.selectedDimension]; omega
  obtain ⟨pos,dim,_,large,low⟩ := OptimalRecovery.lower_dimension_inversion hp hm hq
  rw [same] at pos dim large low
  refine ⟨pos,dim,large,(le_trans ?_ low)⟩
  apply le_min (min_le_left ..)
  apply le_min _ (min_le_right ..)
  apply (min_le_left ..).trans
  have log3 : 1≤log 3 := (le_log_iff_exp_le (by norm_num)).mpr exp_one_lt_three.le
  have l := log_le_log (by positivity : 0<(m:ℝ)) (show (m:ℝ)≤m+1 by linarith)
  simp only [m,Nat.cast_pow,Nat.cast_ofNat,log_pow] at l
  simp only [m,Nat.cast_pow,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left log3 (Nat.cast_nonneg p)]

theorem embedded_price {n p s : ℕ} {K : Set (Space n)} (ck : IsCompact K)
    (pos : 0<s) (dim : s≤p) (Q : Space n →L[ℝ] Space (3^s))
    (inside : cube _ cubeConstant⊆Q '' K) (outside : Q '' K⊆cube _ 1) :
    ENNReal.ofReal (cubeConstant/(2*√π)*√s) ≤
      ENNReal.ofReal (cubeConstant*sphericalConstant s/(2*√(2*(s:ℝ)/(s+1:ℝ)))) ∧
    ENNReal.ofReal (cubeConstant*sphericalConstant s/(2*√(2*(s:ℝ)/(s+1:ℝ)))) ≤ targetNoiselessPrice p K := by
  constructor
  · apply ENNReal.ofReal_le_ofReal
    have step := sphericalConstant_div_jung_lower pos
    have low : √s/√π≤√(((s:ℝ)+1)/π) := by rw [←sqrt_div (by positivity)]; exact sqrt_le_sqrt ((div_le_div_iff_of_pos_right pi_pos).mpr (by linarith))
    have h := mul_le_mul_of_nonneg_left (low.trans step) (show 0≤cubeConstant/2 by linarith [cubeConstant_gt])
    linarith only [show cubeConstant/(2*√π)*√s=cubeConstant/2*(√s/√π) by ring,
      show cubeConstant*sphericalConstant s/(2*√(2*(s:ℝ)/(s+1:ℝ)))=cubeConstant/2*(sphericalConstant s/√(2*(s:ℝ)/(s+1:ℝ))) by ring,h]
  · have proof := @net_parameter_price n s K ck pos 1 zero_lt_one le_rfl
    rw [(net_coefficients s).2.1] at proof
    have raw := proof Q inside outside
    apply le_trans _ ((raw.trans (noiselessPrice_mono_dims K le_rfl dim)).trans (le_iSup (fun m => noiselessPrice m p K) (3^s-s)))
    apply ENNReal.ofReal_le_ofReal
    norm_num; exact le_of_eq (by ring)

end Paper.CubeRecovery
