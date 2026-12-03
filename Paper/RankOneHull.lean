import Paper.RankOneTail

/-! The tail ellipsoid description of the normalized rank-one covariance class. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom (n+1)}
variable {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}
variable {δ g : ℝ}

/-- Coordinates transverse to the full nominal top eigenspace. -/
def tailCoords (v : Fin (n+1) → Space (n+1)) (a : Fin (n+1) → ℝ) :
    Space (n+1) →ₗ[ℝ] (Fin (n+1) → ℝ) :=
  LinearMap.pi fun i => if a i = a 0 then 0 else (innerSL ℝ (v i)).toLinearMap

/-- Dummy axis values on the identically zero top coordinates. -/
def tailGap (a : Fin (n+1) → ℝ) (g : ℝ) (i : Fin (n+1)) :=
  if a i = a 0 then g else a 0 - a i

private theorem loss_moments (hA : A.IsPositive) (hf : OrderedFrame A v a)
    {u : Space (n+1)} (hu : ‖u‖ = 1) (g : ℝ) :
    let z := tailCoords v a u
    let G := tailGap a g
    let q := a 0 - ⟪A u,u⟫
    (∑ i, (z i)^2 * G i) = q ∧
      (∑ i, (z i)^2 * (G i)^2) = ‖rankOneResidual A u‖^2 + q^2 := by
  obtain ⟨b,rfl⟩ : ∃ b : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)),
      (b : Fin (n+1) → Space (n+1)) = v := ⟨frameBasis hf.1,funext (frameBasis_apply hf.1)⟩
  let w := a 0 • u - A u
  have coef i : ⟪b i,w⟫ = (a 0-a i)*⟪b i,u⟫ := by
    simp only [w,inner_sub_right,real_inner_smul_right,← hA.inner_left_eq_inner_right,
      hf.2.2,real_inner_smul_left,sub_mul]
  have wi : ⟪w,u⟫ = a 0 - ⟪A u,u⟫ := by simp [w, inner_sub_left,real_inner_smul_left,hu]
  dsimp only
  constructor
  · rw [←wi,← b.sum_inner_mul_inner w u]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (b i) w,coef]
    by_cases hi : a i = a 0 <;> simp [tailCoords,tailGap,hi]; ring
  · have hr : rankOneResidual A u = A u - ⟪A u,u⟫ • u := by
      rw [rankOneResidual,Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_unit_singleton ℝ hu,real_inner_comm]
    have hsq : ‖w‖^2 = ‖rankOneResidual A u‖^2 + (a 0 - ⟪A u,u⟫)^2 := by
      simp only [w,hr,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs,
        real_inner_smul_left,real_inner_smul_right,real_inner_comm u (A u)]
      ring
    rw [←hsq,← b.sum_sq_inner_right w]
    apply Finset.sum_congr rfl
    intro i _
    rw [coef]
    by_cases hi : a i = a 0 <;> simp [tailCoords,tailGap,hi]; ring

/-- Membership on the unit sphere depends only on the transverse coordinates,
which range over the convex union of ellipsoids of Appendix K. -/
theorem rankOne_sphere_iff_tail (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0-a i)
    {u : Space (n+1)} (hu : ‖u‖ = 1) :
    u ∈ covarianceClass A 0 δ 1 ↔ tailCoords v a u ∈ ellipticTail δ (tailGap a g) := by
  let z := tailCoords v a u
  let G := tailGap a g
  let q := a 0 - ⟪A u,u⟫
  have ge (i) : g ≤ G i := by
    by_cases h : a i = a 0
    · simp [G,tailGap,h]
    · simpa [G,tailGap,h] using (hgap i).resolve_left h
  have pos (i) := hg.trans_le (ge i)
  obtain ⟨h1,h2⟩ := loss_moments hA hf hu g
  change ∑ i, (z i)^2 * G i = q at h1
  change ∑ i, (z i)^2 * (G i)^2 = ‖rankOneResidual A u‖^2+q^2 at h2
  have q0 : 0 ≤ q := h1 ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (by linarith [pos i]))
  have form (t : ℝ) : (∑ i, (z i)^2*(G i*(G i-2*t))) =
      ‖rankOneResidual A u‖^2+q^2-2*t*q := by
    rw [←h2,←h1,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro _ _; ring
  rw [rankOne_direction_iff hA hf hδ hg hgap hu, ellipticTail_iff hδ.le pos]
  constructor
  · rintro ⟨hq,hr⟩
    refine ⟨q,⟨q0,hq⟩,?_⟩
    change ∑ i, (z i)^2*(G i*(G i-2*q)) ≤ _
    rw [form]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hr 2]
  · rintro ⟨t,ht,hs⟩
    change ∑ i, (z i)^2*(G i*(G i-2*t)) ≤ δ^2-t^2 at hs
    have low : (g-2*t)*q ≤ ∑ i, (z i)^2*(G i*(G i-2*t)) := by
      rw [←h1,Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      have hGi : 0 ≤ G i := by linarith [pos i]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (z i)) hGi) (sub_nonneg.mpr (ge i))]
    rw [form] at hs low
    constructor
    · change q ≤ δ
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (by linarith [ht.2] : 0 ≤ g-2*t),
        mul_pos hδ (sub_pos.mpr hg),sq_nonneg (δ-t)]
    · apply le_of_sq_le_sq _ hδ.le
      nlinarith [sq_nonneg (q-t)]

/-- The admissible subspaces are homogeneous at every amplitude. -/
theorem covarianceClass_rescale {k : Fin (n+1)} {x : Space (n+1)} {M N c : ℝ}
    (hx : x ∈ covarianceClass A k δ M) (h : ‖c • x‖ ≤ N) :
    c • x ∈ covarianceClass A k δ N := by
  obtain ⟨_,C,hC,hd,V,b,hf,hx⟩ := hx
  exact ⟨h,C,hC,hd,V,b,hf,fun i hi => by simp [real_inner_smul_right,hx i hi]⟩

private theorem norm_normalize {x : Space (n+1)} {M : ℝ} (hM : 0 < M)
    (hx : ‖x‖ = M) : ‖M⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),hx,inv_mul_cancel₀ hM.ne']

/-- The exact direction test on the sphere of any positive amplitude. -/
theorem rankOne_boundary_iff_tail (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0-a i)
    {M : ℝ} (hM : 0 < M) {x : Space (n+1)} (hx : ‖x‖ = M) :
    x ∈ covarianceClass A 0 δ M ↔ M⁻¹ • tailCoords v a x ∈ ellipticTail δ (tailGap a g) := by
  rw [←map_smul,←rankOne_sphere_iff_tail hA hf hδ hg hgap (norm_normalize hM hx)]
  constructor
  · intro h
    exact covarianceClass_rescale h (norm_normalize hM hx).le
  · intro h
    have eq : M • (M⁻¹ • x) = x := by rw [smul_smul,mul_inv_cancel₀ hM.ne',one_smul]
    have hn : ‖M • (M⁻¹ • x)‖ ≤ M := by rw [eq]; exact hx.le
    simpa only [eq] using covarianceClass_rescale h hn

/-- In the convex hull, every state satisfies the ball and normalized tail
constraints of the ruled hull of Appendix K. -/
theorem rankOne_hull_constraints (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0-a i)
    {M : ℝ} (hM : 0 < M) {x : Space (n+1)} (hx : x ∈ convexHull ℝ (covarianceClass A 0 δ M)) :
    ‖x‖ ≤ M ∧ M⁻¹ • tailCoords v a x ∈ ellipticTail δ (tailGap a g) := by
  let S := ellipticTail δ (tailGap a g)
  have pos (i) : 2*δ < tailGap a g i := by
    by_cases h : a i = a 0
    · simpa [tailGap,h] using hg
    · simpa [tailGap,h] using hg.trans_le ((hgap i).resolve_left h)
  have cv : Convex ℝ S := ellipticTail_convex hδ.le pos
  have zS : 0 ∈ S := ⟨0,⟨le_rfl,hδ.le⟩,0,by simp,by simp,by simp⟩
  let f : Space (n+1) →ₗ[ℝ] (Fin (n+1) → ℝ) := M⁻¹ • tailCoords v a
  have incl : covarianceClass A 0 δ M ⊆ Metric.closedBall 0 M ∩ f ⁻¹' S := by
    intro y hy
    refine ⟨by simpa [Metric.mem_closedBall] using hy.1,?_⟩
    change M⁻¹ • tailCoords v a y ∈ S
    by_cases hn : y=0
    · simpa [hn] using zS
    have hpos := norm_pos_iff.mpr hn
    let u := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := norm_normalize hpos rfl
    have hk : u ∈ covarianceClass A 0 δ 1 := covarianceClass_rescale hy hu.le
    have ut := (rankOne_sphere_iff_tail hA hf hδ hg hgap hu).mp hk
    have ht := (cv.starConvex zS).smul_mem ut (div_nonneg hpos.le hM.le) ((div_le_one hM).mpr hy.1)
    have eq : (‖y‖/M)*‖y‖⁻¹ = M⁻¹ := by field_simp
    simpa only [u,map_smul,smul_smul,eq] using ht
  have hc := convexHull_min incl ((convex_closedBall (0 : Space (n+1)) M).inter (cv.linear_preimage f)) hx
  exact ⟨by simpa [Metric.mem_closedBall] using hc.1,hc.2⟩

end Paper
