import ScalarPrice.Basic

/-! Half-differences and the noiseless hyperplane experiments of Theorem 6.2. -/

noncomputable section
namespace ScalarPrice
open Set
open scoped Pointwise
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : Set E}

theorem halfDiff_zero (hne : K.Nonempty) : 0 ∈ halfDiff K := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx, x, hx, by simp⟩

theorem halfDiff_compact (hK : IsCompact K) : IsCompact (halfDiff K) := by
  let f := fun p : E × E => (2 : ℝ)⁻¹ • (p.1 - p.2)
  have heq : halfDiff K = f '' (K ×ˢ K) := by
    ext h
    constructor
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨(x,z), ⟨hx,hz⟩, rfl⟩
    · rintro ⟨⟨x,z⟩, ⟨hx,hz⟩, rfl⟩
      exact ⟨x, hx, z, hz, rfl⟩
  rw [heq]
  exact (hK.prod hK).image (by dsimp [f]; fun_prop)

theorem halfDiff_subset_hull (hsym : ∀ x ∈ K, -x ∈ K) :
    halfDiff K ⊆ convexHull ℝ K := by
  rintro _ ⟨x, hx, z, hz, rfl⟩
  rw [sub_eq_add_neg, smul_add]
  exact (convex_convexHull ℝ K) (subset_convexHull ℝ K hx)
    (subset_convexHull ℝ K (hsym z hz)) (by norm_num) (by norm_num) (by norm_num)

theorem halfDiff_star (hstar : StarConvex ℝ 0 K) : StarConvex ℝ 0 (halfDiff K) := by
  rintro _ ⟨x, hx, z, hz, rfl⟩ a b ha hb hab
  have hb' : b ≤ 1 := by linarith
  refine ⟨b • x, hstar.smul_mem hx hb hb', b • z, hstar.smul_mem hz hb hb', ?_⟩
  simp only [smul_zero, zero_add, ← smul_sub]
  exact smul_comm _ _ _

/-- The inverse-scaling test is precisely the manuscript's pointwise set inclusion. -/
theorem dilation_iff_subset_smul {b : ℝ} (hb : 1 ≤ b) :
    (∀ x ∈ convexHull ℝ K, b⁻¹ • x ∈ halfDiff K) ↔ convexHull ℝ K ⊆ b • halfDiff K := by
  have hne : b ≠ 0 := (zero_lt_one.trans_le hb).ne'
  exact ⟨fun h x hx => (mem_smul_set_iff_inv_smul_mem₀ hne _ x).2 (h x hx),
    fun h x hx => (mem_smul_set_iff_inv_smul_mem₀ hne _ x).1 (h hx)⟩

def hyperTarget (u : E) : E →L[ℝ] ℝ := innerSL ℝ u

/-- For unit `u`, the ambient-valued orthogonal projection onto its perpendicular space. -/
def hyperObs (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (hyperTarget u).smulRight u

theorem hyperObs_apply (u x : E) : hyperObs u x = x - hyperTarget u x • u := rfl

/-- Identification of the test operator with mathlib's orthogonal projection. -/
theorem hyperObs_eq_projection {u : E} (hu : ‖u‖ = 1) :
    hyperObs u = (Submodule.span ℝ ({u} : Set E)).orthogonal.starProjection := by
  ext x
  rw [hyperObs_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ hu]
  rfl

theorem hyperTarget_self {u : E} (hu : ‖u‖ = 1) : hyperTarget u u = 1 := by
  simp [hyperTarget, innerSL_apply_apply, hu]

private theorem ambiguity_attained {S : Set E} (hS : IsCompact S)
    (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) (ε : ℝ)
    (hne : {x | x ∈ S ∧ ‖O x‖ ≤ ε}.Nonempty) :
    ∃ x ∈ S, ‖O x‖ ≤ ε ∧ T x = ambiguity S O T ε := by
  have hc : IsCompact {x | x ∈ S ∧ ‖O x‖ ≤ ε} :=
    hS.inter_right (isClosed_le O.continuous.norm continuous_const)
  obtain ⟨x, ⟨hx, hox⟩, htx⟩ :=
    (hc.image T.continuous).sSup_mem (hne.image T)
  exact ⟨x, hx, hox, htx⟩

/-- Each feasible hull point bounds the signed maximum from below. -/
theorem le_ambiguity_hull (hK : IsCompact K) (O : E →L[ℝ] F)
    (T : E →L[ℝ] ℝ) {x : E} (hx : x ∈ convexHull ℝ K) {ε : ℝ} (he : ‖O x‖ ≤ ε) :
    T x ≤ ambiguity (convexHull ℝ K) O T ε := by
  obtain ⟨c, hc⟩ := hK.bddAbove_image T.continuous.continuousOn
  have hsub : convexHull ℝ K ⊆ {z | T z ≤ c} :=
    convexHull_min (fun z hz => hc (mem_image_of_mem T hz))
      (convex_halfSpace_le T.toLinearMap.isLinear c)
  apply le_csSup _ (mem_image_of_mem T (show x ∈ {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε}
    from ⟨hx, he⟩))
  exact ⟨c, fun _ ⟨z, hz, heq⟩ => heq ▸ hsub hz.1⟩

/-- The noiseless hyperplane comparisons force the geometric dilation, including in
dimension zero (where only the zero-vector branch is used). -/
theorem dilation_of_hyper (hK : IsCompact K) (hne : K.Nonempty)
    (_hsym : ∀ x ∈ K, -x ∈ K) (hstar : StarConvex ℝ 0 K) {b : ℝ} (hb : 1 ≤ b)
    (htest : ∀ u : E, ‖u‖ = 1 →
      ambiguity (convexHull ℝ K) (hyperObs u) (hyperTarget u) 0 ≤
        b * ambiguity (halfDiff K) (hyperObs u) (hyperTarget u) 0) :
    ∀ x ∈ convexHull ℝ K, b⁻¹ • x ∈ halfDiff K := by
  intro x hx
  by_cases hx0 : x = 0
  · simpa [hx0] using halfDiff_zero hne
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hb0 : 0 < b := by linarith
  let u := NormedSpace.normalize x
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hx0
  have hxu : ‖x‖ • u = x := NormedSpace.norm_smul_normalize x
  have htx : hyperTarget u x = ‖x‖ := by
    calc
      _ = hyperTarget u (‖x‖ • u) := congrArg (hyperTarget u) hxu.symm
      _ = ‖x‖ := by simp [hyperTarget_self hu]
  have hox : hyperObs u x = 0 := by rw [hyperObs_apply, htx, hxu, sub_self]
  obtain ⟨z, hz, hoz, htz⟩ := ambiguity_attained (halfDiff_compact hK)
    (hyperObs u) (hyperTarget u) 0 ⟨0, halfDiff_zero hne, by simp⟩
  have hline : z = hyperTarget u z • u :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hoz)
  have hsize : ‖x‖ ≤ b * hyperTarget u z := by
    rw [htz, ← htx]
    exact (le_ambiguity_hull hK _ _ hx (by simp [hox])).trans (htest u hu)
  have htpos : 0 < hyperTarget u z := by
    by_contra! hn
    exact hr.not_ge (hsize.trans (mul_nonpos_of_nonneg_of_nonpos hb0.le hn))
  let c := (b⁻¹ * ‖x‖) / hyperTarget u z
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (inv_nonneg.mpr hb0.le) hr.le) htpos.le
  have hc1 : c ≤ 1 := by
    apply (div_le_iff₀ htpos).mpr
    rw [one_mul, ← div_eq_inv_mul]
    exact (div_le_iff₀ hb0).mpr (by simpa [mul_comm] using hsize)
  have heq : c • z = b⁻¹ • x := by
    calc
      c • z = c • (hyperTarget u z • u) := congrArg (c • ·) hline
      _ = (b⁻¹ * ‖x‖) • u := by rw [smul_smul, div_mul_cancel₀ _ htpos.ne']
      _ = b⁻¹ • x := by rw [← smul_smul, hxu]
  exact heq ▸ (halfDiff_star hstar).smul_mem hz hc0 hc1

end ScalarPrice
