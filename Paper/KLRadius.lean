import Paper.KLConsequences

/-! Comparison of finite-projection tail thresholds with the four terms in
Koltchinskii–Lounici. All constants below are independent of the projection. -/
noncomputable section
namespace Paper.KLCovariance
open Real

theorem projected_threshold_le {n : ℕ} (hn : 0 < n)
    {s c w a m L t : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hcs : c ≤ s)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hm : 0 ≤ m) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (mean : m ≤ a * (w * √(s / n) + w^2 / n))
    (lip : L ≤ (√(n:ℝ))⁻¹ * √s) :
    m + 2*L*√(2*t)*√(c+m) + 2*L^2*t ≤
      (4*a+12)*s*fourTerms n (w^2/s) t := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  let b := fourTerms n (w^2/s) t
  let v := √s * √(t/n)
  let q := L * √(2*t)
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have v0 : 0 ≤ v := by dsimp [v]; positivity
  have qs : q^2 = 2*L^2*t := by dsimp [q]; rw [mul_pow, sq_sqrt (by positivity)]; ring
  have v2 : v^2 = s*(t/n) := by dsimp [v]; rw [mul_pow, sq_sqrt hs.le, sq_sqrt (by positivity)]
  have qle : q ≤ 2*v := by
    dsimp [q,v]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_div ht]
    have h2 : √(2:ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    calc _ ≤ ((√(n:ℝ))⁻¹ * √s) * (2 * √t) := by gcongr
         _ = _ := by ring
  have shift : √(c+m) ≤ √s + √m := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_sqrt hs.le, sq_sqrt hm, mul_nonneg (sqrt_nonneg s) (sqrt_nonneg m), hcs]
  have young : 2*q*√m ≤ m + q^2 := by nlinarith only [sq_nonneg (√m-q), sq_sqrt hm]
  have intermediate : m+2*L*√(2*t)*√(c+m)+2*L^2*t ≤
      2*m+4*s*√(t/n)+8*s*(t/n) := by
    have e := mul_le_mul_of_nonneg_left shift (mul_nonneg (by norm_num : (0:ℝ)≤2) q0)
    have qs_bound := mul_le_mul_of_nonneg_right qle (sqrt_nonneg s)
    have qq := pow_le_pow_left₀ q0 qle 2
    have vs : v*√s = s*√(t/n) := by dsimp [v]; rw [mul_right_comm, Real.mul_self_sqrt hs.le]
    change m+2*L*√(2*t)*√(c+m)+2*L^2*t ≤ _
    rw [show 2*L*√(2*t) = 2*q by dsimp [q]; ring, ←qs]
    nlinarith only [e, young, qs_bound, qq, vs, v2]
  have w1 : w * √(s/n) = s * √(w^2/s/n) := by
    rw [sqrt_div hs.le, sqrt_div (by positivity : 0 ≤ w^2/s), sqrt_div (sq_nonneg _),
      sqrt_sq hw]
    have h := Real.sq_sqrt hs.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hs), ne_of_gt (Real.sqrt_pos.mpr hN)]
    rw [h]
  have w2 : w^2/n = s*(w^2/s/n) := by field_simp
  have r1 : √(w^2/s/n) ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have r2 : w^2/s/n ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have t1 : √(t/n) ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have t2 : t/n ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  rw [w1,w2] at mean
  have m_le := mean.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left r1 hs.le) (mul_le_mul_of_nonneg_left r2 hs.le)) ha)
  change _ ≤ (4*a+12)*s*b
  apply intermediate.trans
  nlinarith only [m_le, mul_le_mul_of_nonneg_left t1 hs.le, mul_le_mul_of_nonneg_left t2 hs.le]

end Paper.KLCovariance
