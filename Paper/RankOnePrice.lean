import Paper.RankOneHull
import ScalarPrice

/-! Chord constructions for the rank-one price. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace ENNReal
variable {n : ℕ} {A : Endom (n+1)}
variable {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}
variable {δ g M : ℝ}

private theorem tail_top (hf : OrderedFrame A v a) {j : Fin (n+1)} (hj : a j = a 0) :
    tailCoords v a (v j) = 0 := by
  ext i
  by_cases h : a i = a 0
  · simp [tailCoords,h]
  · have ij : i ≠ j := fun e => h (e ▸ hj)
    simp [tailCoords,h,orthonormal_iff_ite.mp hf.1 i j,ij]

/-- The ruled hull always admits a half-chord representation after shrinking by two. -/
theorem rankOne_half_mem (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0-a i)
    (hM : 0 < M) {x : Space (n+1)} (hx : x ∈ convexHull ℝ (covarianceClass A 0 δ M)) :
    (2:ℝ)⁻¹ • x ∈ halfDiff (covarianceClass A 0 δ M) := by
  obtain ⟨hn,hs⟩ := rankOne_hull_constraints hA hf hδ hg hgap hM hx
  obtain ⟨u,hu,ht,hu0⟩ : ∃ u : Space (n+1), ‖u‖=1 ∧ tailCoords v a u = 0 ∧ 0 ≤ ⟪x,u⟫ := by
    rcases le_total 0 ⟪x,v 0⟫ with h|h
    · exact ⟨v 0,hf.1.norm_eq_one _,tail_top hf rfl,h⟩
    · exact ⟨-(v 0),by simp [hf.1.norm_eq_one],by simp [tail_top hf (j:=0) rfl],by simpa using h⟩
  have base : M ≤ ‖x+M • u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hM,hu,mul_one]
    nlinarith [mul_nonneg hM.le hu0,sq_nonneg ‖x‖]
  let f := fun t : ℝ => ‖x+t • u‖
  have sol := intermediate_value_Icc hM.le (f:=f) (by dsimp [f]; fun_prop)
  obtain ⟨t,ht',hxt⟩ := sol (show M ∈ Icc (f 0) (f M) from ⟨by simpa [f] using hn,base⟩)
  have hkt : M • u ∈ covarianceClass A 0 δ M := by
    have hnu : ‖M • u‖ = M := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hM,hu]
    apply (rankOne_boundary_iff_tail hA hf hδ hg hgap hM hnu).mpr
    rw [map_smul,ht,smul_zero,smul_zero]
    exact ⟨0,⟨le_rfl,hδ.le⟩,0,by simp,by simp,by simp⟩
  have hkr : t • u ∈ covarianceClass A 0 δ M := by
    have he : (t/M) • (M • u) = t • u := by rw [smul_smul,div_mul_cancel₀ _ hM.ne']
    rw [←he]
    exact covarianceClass_star.smul_mem hkt (div_nonneg ht'.1 hM.le) ((div_le_one hM).mpr ht'.2)
  have hkx : x+t • u ∈ covarianceClass A 0 δ M := by
    apply (rankOne_boundary_iff_tail hA hf hδ hg hgap hM hxt).mpr
    simpa [ht] using hs
  exact ⟨_,hkx,_,hkr,by rw [add_sub_cancel_right]⟩

theorem rankOne_dilation_le_two (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0-a i)
    (hM : 0 < M) : dilationPrice (covarianceClass A 0 δ M) ≤ 2 := by
  have h := iInf_le (fun b : {b : ℝ // 1≤b ∧ ∀ x ∈ convexHull ℝ (covarianceClass A 0 δ M),
    b⁻¹ • x ∈ halfDiff (covarianceClass A 0 δ M)} => ENNReal.ofReal b.val)
    ⟨2,by norm_num,fun _ hx => rankOne_half_mem hA hf hδ hg hgap hM hx⟩
  simpa [dilationPrice] using h

private theorem transverse_top (hf : OrderedFrame A v a) {j : Fin (n+1)}
    (hj : j ≠ 0) (haj : a j=a 0) (x : Space (n+1)) :
    ∃ u : Space (n+1), ‖u‖=1 ∧ tailCoords v a u=0 ∧ ⟪x,u⟫=0 := by
  by_cases h : ⟪x,v 0⟫ = 0
  · exact ⟨v 0,hf.1.norm_eq_one _,tail_top hf rfl,h⟩
  let w := ⟪x,v j⟫ • v 0 - ⟪x,v 0⟫ • v j
  have wi : ⟪v j,w⟫ = -⟪x,v 0⟫ := by
    simp [w,inner_sub_right,real_inner_smul_right,orthonormal_iff_ite.mp hf.1,hj,hf.1.norm_eq_one]
  have wn : w ≠ 0 := fun e => h (by simpa [e] using wi.symm)
  have wx : ⟪x,w⟫ = 0 := by simp [w,inner_sub_right,real_inner_smul_right,mul_comm]
  have wt : tailCoords v a w = 0 := by
    simp [w,tail_top hf (j:=0) rfl,tail_top hf haj]
  refine ⟨‖w‖⁻¹ • w,?_,by simp [wt],by simp [real_inner_smul_right,wx]⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr wn)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr wn)]

/-- A repeated nominal top lets one complete each point in the ruled hull to
two antipodal-tail sphere points by choosing an orthogonal top direction. -/
theorem repeatedTop_halfDiff_eq_hull (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0-a i)
    {j : Fin (n+1)} (hj : j ≠ 0) (haj : a j=a 0) (hM : 0 < M) :
    halfDiff (covarianceClass A 0 δ M) = convexHull ℝ (covarianceClass A 0 δ M) := by
  apply Subset.antisymm (halfDiff_subset_hull (fun _ => covarianceClass_neg))
  intro x hx
  obtain ⟨hn,hs⟩ := rankOne_hull_constraints hA hf hδ hg hgap hM hx
  obtain ⟨u,hu,ht,hu0⟩ := transverse_top hf hj haj x
  let t := Real.sqrt (M^2-‖x‖^2)
  have t2 : t^2 = M^2-‖x‖^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hn 2))
  have endpoint (s : ℝ) (h : s^2 = t^2) : x+s • u ∈ covarianceClass A 0 δ M := by
    have hw : ‖x+s • u‖ = M := by
      have hs' : ‖x+s • u‖^2 = M^2 := by
        rw [norm_add_sq_real,real_inner_smul_right,hu0,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
        linarith
      nlinarith [norm_nonneg (x+s • u)]
    apply (rankOne_boundary_iff_tail hA hf hδ hg hgap hM hw).mpr
    simpa [ht] using hs
  exact ⟨_,endpoint t rfl,_,covarianceClass_neg (endpoint (-t) (by ring)),by module⟩

/-- The scalar minimax price for a repeated separated nominal top is one. -/
theorem repeatedTop_price (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0-a i)
    {j : Fin (n+1)} (hj : j ≠ 0) (haj : a j=a 0) (hM : 0 < M) :
    allPrice (covarianceClass A 0 δ M) = 1 := by
  let K := covarianceClass A (0 : Fin (n+1)) δ M
  have e := repeatedTop_halfDiff_eq_hull hA hf hδ hg hgap hj haj hM
  have p := exact_scalar_linearization_price (covarianceClass_compact (A:=A) (k:=0) (M:=M) (δ:=δ))
    ⟨0,zero_mem_covarianceClass hA hδ.le hM.le⟩ (fun _ => covarianceClass_neg) covarianceClass_star
  rw [p.1,p.2.1]
  apply le_antisymm
  · have hi := iInf_le (fun b : {b : ℝ // 1≤b ∧ ∀ x ∈ convexHull ℝ K, b⁻¹ • x ∈ halfDiff K} =>
      ENNReal.ofReal b.val) ⟨1,le_rfl,fun x hx => by simpa [K,e] using hx⟩
    simpa [K,dilationPrice] using hi
  · apply le_iInf; intro b; simpa using ENNReal.ofReal_le_ofReal b.property.1

end Paper
