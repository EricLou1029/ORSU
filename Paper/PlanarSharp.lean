import ScalarPrice.Geometry
import ScalarPrice.Prices

/-! Sharpness of the two planar sectors in Appendix F, in ambient Hilbert
space. A single point on the segment between the two contacts suffices. -/
noncomputable section
namespace Paper
open ScalarPrice Set
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem two_le_dilationPrice_of_cone {K : Set E} {v w : E} {M c d : ℝ}
    (hM : 0 < M) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v,w⟫ = 0)
    (hd : 0 < d) (hdc : d < c) (hunit : c^2+d^2 = 1)
    (hsize : ∀ x ∈ K, ‖x‖ ≤ M) (hcone : ∀ x ∈ K, c*|⟪w,x⟫| ≤ d*|⟪v,x⟫|)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hp : M • (c • v + d • w) ∈ K) (hm : M • ((-c) • v + d • w) ∈ K) :
    (2 : ℝ≥0∞) ≤ ScalarPrice.dilationPrice K := by
  have hc := lt_trans hd hdc
  let q := c • v + d • w
  have hq : ‖q‖ = 1 := by
    have h := real_inner_self_eq_norm_sq q
    dsimp [q] at h
    rw [inner_add_left,inner_add_right,inner_add_right] at h
    simp [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos hc,abs_of_pos hd,hv,hw,hvw,show ⟪w,v⟫ = 0 by rwa [real_inner_comm]] at h
    change c^2+d^2 = ‖q‖^2 at h
    nlinarith [norm_nonneg q]
  have support (z : E) (hz : z ∈ K) : ⟪q,z⟫ ≤ M := by
    exact (real_inner_le_norm _ _).trans (by simpa [hq] using hsize _ hz)
  have negSupport (z : E) (hz : z ∈ K) (hzv : ⟪v,z⟫ ≤ 0) : ⟪q,z⟫ ≤ 0 := by
    have h := hcone z hz
    rw [abs_of_nonpos hzv] at h
    have hh : ⟪w,z⟫ ≤ -⟪v,z⟫ := (le_abs_self _).trans (le_of_mul_le_mul_left
      (h.trans (mul_le_mul_of_nonneg_right hdc.le (neg_nonneg.mpr hzv))) hc)
    dsimp [q]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hh hd.le,mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hdc.le) hzv]
  apply le_iInf
  rintro ⟨b,hb,hi⟩
  suffices h : 2 ≤ b by simpa using ENNReal.ofReal_le_ofReal h
  by_contra! h
  let s := b/2
  have hs : 0 < s := by dsimp [s]; linarith
  have hlt : s < 1 := by dsimp [s]; linarith
  let u := M • ((s*c) • v + d • w)
  have hull : u ∈ convexHull ℝ K := by
    have hh := (convex_convexHull ℝ K) (subset_convexHull ℝ K hp)
      (subset_convexHull ℝ K hm) (a := (1+s)/2) (b := (1-s)/2)
      (by linarith) (by linarith) (by ring)
    convert hh using 1
    dsimp [u]
    module
  obtain ⟨x,hx,y,hy,hxy⟩ := hi u hull
  let z := -y
  have hz : z ∈ K := hsym _ hy
  have hrep : u = s • (x+z) := by
    have rep := congrArg (fun t : E => b • t) hxy
    simpa [s,z,sub_eq_add_neg,smul_smul,show b ≠ 0 by linarith,div_eq_mul_inv] using rep
  have wv : ⟪w,v⟫ = 0 := by rwa [real_inner_comm]
  have projv : ⟪v,u⟫ = M*(s*c) := by simp [u,inner_add_right,real_inner_smul_right,
    hv,hvw]
  have projw : ⟪w,u⟫ = M*d := by simp [u,inner_add_right,real_inner_smul_right,
    hw,wv]
  have proj (t : E) : ⟪t,u⟫ = s*(⟪t,x⟫ + ⟪t,z⟫) := by
    rw [hrep,real_inner_smul_right,inner_add_right]
  have signs : ⟪v,x⟫ ≤ 0 ∨ ⟪v,z⟫ ≤ 0 := by
    by_contra! pos
    have le (y : E) (hy : y ∈ K) (hvy : 0 < ⟪v,y⟫) : c*⟪w,y⟫ ≤ d*⟪v,y⟫ := by
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (by
        simpa [abs_of_pos hvy] using hcone y hy)
    have hh := mul_le_mul_of_nonneg_left (add_le_add (le x hx pos.1) (le z hz pos.2)) hs.le
    have bad : c*⟪w,u⟫ ≤ d*⟪v,u⟫ := by rw [proj w,proj v]; linarith only [hh]
    rw [projw,projv] at bad
    nlinarith only [bad,mul_pos (mul_pos hM (mul_pos hd hc)) (sub_pos.mpr hlt)]
  have hup : ⟪q,u⟫ ≤ s*M := by
    rw [proj q]
    apply mul_le_mul_of_nonneg_left _ hs.le
    rcases signs with h | h
    · linarith only [negSupport x hx h,support z hz]
    · linarith only [negSupport z hz h,support x hx]
  change ⟪c • v + d • w,u⟫ ≤ _ at hup
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,projv,projw] at hup
  nlinarith only [hup,congrArg (fun t : ℝ => M*s*t) hunit,
    mul_pos (mul_pos hM (sq_pos_of_pos hd)) (sub_pos.mpr hlt)]

end Paper
