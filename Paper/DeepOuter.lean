import Paper.DeepOuterRepresentation
/-! The explicit reciprocal-gap body in Section 7, including its geometric constants. -/
noncomputable section
namespace Paper.DeepOuter
open ScalarPrice ExactLifts PaperGeometry JointOuter Matrix Set
open scoped RealInnerProductSpace Pointwise
variable {n r s t : ℕ} {v : Fin n → Space n} {a : Fin n → ℝ} {A : Endom n}

/-- An actual retained/discarded index partition, including all choices of
the retained frame inside a multiple nominal cutoff. -/
theorem exists_ref_indices (k : Fin n) : ∃ r s : ℕ, ∃ idx : Fin r ⊕ Fin s ≃ Fin n,
    (∀ i, idx (.inl i)≤k) ∧ (∀ j, k < idx (.inr j)) := by
  classical
  let P := fun i : Fin n => i≤k
  let U := {i : Fin n // P i}
  let V := {i : Fin n // ¬P i}
  let idx := ((Fintype.equivFin U).symm.sumCongr (Fintype.equivFin V).symm).trans (Equiv.sumCompl P)
  exact ⟨_,_,idx,fun i => ((Fintype.equivFin U).symm i).property,
    fun j => lt_of_not_ge ((Fintype.equivFin V).symm j).property⟩

/-- The manuscript's compact, solid, square-convex reciprocal-gap body,
with its actual original-state realizations and its explicit SDP. -/
theorem deep_outer_body (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0<δ) (hm : 0<M) :
    let e := frameSplit hf.1 idx
    let h := fun i : Fin r => a (idx (.inl i))
    let l := fun j : Fin s => a (idx (.inr j))
    let θ := a k-2*δ
    let K := covarianceClass A k δ M
    let C := body e h l θ δ M
    IsCompact C ∧ Convex ℝ C ∧ nominalSolid C v ∧ Convex ℝ (nominalSquares v '' C) ∧
      (∀ x, x∈C ↔ ‖x‖≤M ∧ mask l θ (e x).snd.ofLp ∈ (2*δ*M) • schurBody (symbol h l θ)) ∧
      (∀ x, x∈C ↔ (ballBlock x M).PosSemidef ∧ linearLift (symbol h l θ) (2*δ) M (mask l θ (e x).snd.ofLp)) ∧
      convexHull ℝ K ⊆ C ∧ C ⊆ (2*Real.sqrt 5) • halfDiff K ∧ C ⊆ (3:ℝ) • convexHull ℝ K := by
  obtain ⟨outer,inner⟩ := body_geometry hA hf k idx hh ht hd.le hm
  obtain ⟨compact,convex⟩ := body_compact_convex (frameSplit hf.1 idx)
    (fun i => a (idx (.inl i))) (fun j => a (idx (.inr j))) (a k-2*δ) hd.le hm.le
  refine ⟨compact,convex,body_nominal_solid hf.1 idx _ _ _ _ _,body_nominal_square_convex _ _ _ _ _ _ hm.le,
    mem_body_iff_schur _ _ _ _ hd hm,body_semidefinite _ _ _ _ hd hm.le,convexHull_min outer convex,?_,?_⟩
  · intro x hx; exact (mem_smul_set_iff_inv_smul_mem₀ (by positivity : 2*Real.sqrt 5≠0) _ _).mpr (inner x hx).1
  · intro x hx; exact (mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (3:ℝ)≠0) _ _).mpr (inner x hx).2

/-- Restricting to exactly the genuine deep rows discards only zero padding
and leaves both the Schur body and its budgeted forms unchanged. -/
theorem pure_rows {D : Mat s r} (ι : Fin t ↪ Fin s) (zero : ∀ j∉range ι, ∀ i, D j i=0)
    {z : Vec s} (hz : ∀ j∉range ι, z j=0) (ρ M : ℝ) :
    z∈factors D ρ M ↔ (z ∘ ι)∈factors (fun j i => D (ι j) i) ρ M := by
  classical
  constructor
  · rintro ⟨Y,c,hY,hc,he⟩
    refine ⟨fun j i => Y (ι j) i,c,fun x => ?_,hc,fun j => he (ι j)⟩
    apply le_trans _ (hY x)
    change ∑ j, ((Y*ᵥx) (ι j))^2 ≤ ∑ j, ((Y*ᵥx) j)^2
    rw [←Finset.sum_map (f:=fun j => ((Y*ᵥx) j)^2) Finset.univ ι]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  · rintro ⟨W,c,hW,hc,he⟩
    let Y : Mat s r := Function.extend ι W (fun _ _ => 0)
    have yi (i) : Y (ι i)=W i := ι.injective.extend_apply W _ i
    have yo (j) (h : j∉range ι) : Y j=0 := Function.extend_apply' W _ j h
    refine ⟨Y,c,fun x => ?_,hc,fun j => ?_⟩
    · apply le_trans _ (hW x)
      rw [←Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι))
        (show ∀ j∈Finset.univ, j∉Finset.univ.map ι → ((Y*ᵥx) j)^2=0 by
          intro j _ hj
          have ho : j∉range ι := by simpa using hj
          simp [mulVec,yo j ho])]
      simp [mulVec,yi]
    · by_cases hj : j∈range ι
      · obtain ⟨j,rfl⟩ := hj; simpa [yi] using he j
      · simp [zero j hj,hz j hj]

/-- In the original deep-row indexing the symbol has exactly the reciprocal
spectral gaps, with no shallow or repeated-cutoff row included. -/
theorem pure_body_coordinates (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (h : Vec r) (l : Vec s) (θ : ℝ) (ι : Fin t ↪ Fin s) (hi : ∀ j, j∈range ι ↔ l j<θ)
    {δ M : ℝ} (hd : 0<δ) (hm : 0<M) (x : Space n) :
    x∈body e h l θ δ M ↔ ‖x‖≤M ∧ (fun j => (e x).snd (ι j)) ∈
      (2*δ*M) • schurBody (fun j i => (h i-l (ι j))⁻¹) := by
  let D : Mat t r := fun j i => (h i-l (ι j))⁻¹
  change _ ↔ _ ∧ _ ∈ (2*δ*M) • schurBody D
  rw [schurBody_eq_factors D,dilate_eq_factors D (by positivity) hm]
  change (_ ∧ _ ∈ factors _ _ _) ↔ _
  rw [pure_rows ι (D:=symbol h l θ)
    (fun j hj i => by simp [symbol,(hi j).not.mp hj])
    (fun j hj => by simp [mask,(hi j).not.mp hj])]
  have deep (j) := (hi (ι j)).mp (mem_range_self j)
  simp [D,Function.comp_def,mask,symbol,deep]
end Paper.DeepOuter


