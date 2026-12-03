import Paper.RankOneHull

/-! The convex hull of the separated rank-one covariance class (Appendix K). -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped Pointwise RealInnerProductSpace

variable {n : ℕ} {A : Endom (n+1)} {v : Fin (n+1) → Space (n+1)}
  {a : Fin (n+1) → ℝ} {δ M : ℝ}

/-- A line through a point of the closed ball meets its sphere in each direction. -/
private theorem exists_sphere_point_on_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x u : E) (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ M) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖x + t • u‖ = M := by
  have hr : 0 ≤ 2*M := by linarith [norm_nonneg x]
  have hfar : M ≤ ‖x + (2*M) • u‖ := by
    have h := norm_sub_le (x + (2*M) • u) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu, mul_one] at h
    linarith
  let f := fun t : ℝ => ‖x + t • u‖
  have hit := intermediate_value_Icc hr (f := f) (by dsimp [f]; fun_prop)
  obtain ⟨t, ht, eq⟩ := hit (show M ∈ Icc (f 0) (f (2*M)) from ⟨by simpa [f] using hx, hfar⟩)
  exact ⟨t, ht.1, eq⟩

/-- In coordinates on the full top eigenspace V and its complement Z, the body
`{x | ‖x‖ ≤ M, Π_Z x ∈ M S}` is the convex hull of K. The zero coordinates in
the definition of S embed Z into the ambient frame. `k` is the multiplicity
of the top eigenvalue, so `a k` is the first lower eigenvalue. -/
theorem rankOne_hull_eq (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin (n+1))
    (multiplicity : ∀ i, a i = a 0 ↔ i < k) (hδ : 0 < δ)
    (separated : 2*δ < a 0-a k) (hM : 0 < M) :
    let S := {z : Fin (n+1) → ℝ | (∀ i, a i = a 0 → z i = 0) ∧
      ∃ t ∈ Icc 0 δ, ∑ i, (z i)^2 * ((a 0-a i)*(a 0-a i-2*t)) ≤ δ^2-t^2}
    {x : Space (n+1) | ‖x‖ ≤ M ∧ tailCoords v a x ∈ M • S} =
      convexHull ℝ (covarianceClass A 0 δ M) := by
  intro S
  let g := a 0-a k
  have gap (i) : a i = a 0 ∨ g ≤ a 0-a i := by
    rcases lt_or_ge i k with hi | hi
    · exact Or.inl ((multiplicity i).mpr hi)
    · exact Or.inr (sub_le_sub_left (hf.2.1 hi) _)
  have axis_gap (i) : 2*δ < tailGap a g i := by
    by_cases hi : a i = a 0
    · simpa [tailGap, hi, g] using separated
    · simpa [tailGap, hi] using separated.trans_le ((gap i).resolve_left hi)
  have tail_test (x : Space (n+1)) :
      tailCoords v a x ∈ M • S ↔ M⁻¹ • tailCoords v a x ∈ ellipticTail δ (tailGap a g) := by
    rw [mem_smul_set_iff_inv_smul_mem₀ hM.ne', ellipticTail_iff hδ.le axis_gap]
    let z := M⁻¹ • tailCoords v a x
    have top (i) (hi : a i = a 0) : z i = 0 := by simp [z, tailCoords, hi]
    have sums (t : ℝ) : (∑ i, (z i)^2 * (tailGap a g i * (tailGap a g i-2*t))) =
        ∑ i, (z i)^2 * ((a 0-a i)*(a 0-a i-2*t)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a i = a 0
      · simp [top i hi]
      · simp [tailGap, hi]
    constructor
    · rintro ⟨_, t, ht, bound⟩
      exact ⟨t, ht, (sums t).symm ▸ bound⟩
    · rintro ⟨t, ht, bound⟩
      exact ⟨top, t, ht, (sums t) ▸ bound⟩
  apply Subset.antisymm
  · rintro x ⟨hx, hz⟩
    have htail := (tail_test x).mp hz
    let u := v 0
    have hu : ‖u‖ = 1 := hf.1.norm_eq_one _
    have tu : tailCoords v a u = 0 := by
      ext i
      by_cases hi : a i = a 0
      · simp [tailCoords, hi]
      · have ne : i ≠ 0 := fun eq => hi (congrArg a eq)
        simp [tailCoords, hi, u, orthonormal_iff_ite.mp hf.1 i 0, ne]
    let line : ℝ →ᵃ[ℝ] Space (n+1) := AffineMap.lineMap x (x+u)
    have point (t : ℝ) : line t = x+t • u := by
      simp [line, AffineMap.lineMap_apply_module', add_comm]
    let K := covarianceClass A 0 δ M
    have endpoint (t : ℝ) (ht : ‖x+t • u‖ = M) : line t ∈ convexHull ℝ K := by
      rw [point]
      apply subset_convexHull ℝ K
      apply (rankOne_boundary_iff_tail hA hf hδ separated gap hM ht).mpr
      simpa [tu] using htail
    obtain ⟨s, hs, es⟩ := exists_sphere_point_on_ray x (-u) (by simpa using hu) hx
    obtain ⟨t, ht, et⟩ := exists_sphere_point_on_ray x u hu hx
    have left := endpoint (-s) (by simpa using es)
    have right := endpoint t et
    have cv := (convex_convexHull ℝ K).affine_preimage line
    have inside : (0 : ℝ) ∈ segment ℝ (-s) t := by
      rw [segment_eq_Icc (by linarith : -s ≤ t)]
      exact ⟨neg_nonpos.mpr hs, ht⟩
    have middle := cv.segment_subset left right inside
    change line 0 ∈ convexHull ℝ K at middle
    simpa [point] using middle
  · intro x hx
    obtain ⟨norm_bound, tail_bound⟩ := rankOne_hull_constraints hA hf hδ separated gap hM hx
    exact ⟨norm_bound, (tail_test x).mpr tail_bound⟩

end Paper
