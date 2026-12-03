import Paper.CodimensionExtension

/-! Lemma 10.4 for any finite-dimensional norm equipped with its given coordinate system. -/
noncomputable section
namespace Paper.Codimension
open Set Metric ScalarPrice Target
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n p : ℕ}

/-- The coordinate map records the supplied coordinates of the normed space.
Both the norm of the extension and the norm of the restriction are genuine operator norms
for the original norm, and the dimension in the logarithm is the quotient dimension. -/
theorem theorem_10_4 (e : X ≃L[ℝ] Space n) (E : Submodule ℝ X) (f : E →L[ℝ] Space p)
    (solid : ∀ x ∈ e '' closedBall (0 : X) 1, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) →
      y ∈ e '' closedBall (0 : X) 1)
    (hv : Convex ℝ (coordinateSquares (e '' closedBall (0 : X) 1))) :
    ∃ A : X →L[ℝ] Space p, (∀ x : E, A x=f x) ∧
      ‖A‖ ≤ min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((Module.finrank ℝ (X ⧸ E):ℝ)+1)))*‖f‖ := by
  let C := e '' closedBall (0 : X) 1
  let K := E.map e.toLinearMap
  let k := Module.finrank ℝ K
  let R : E ≃L[ℝ] K := e.submoduleMap E
  let D := (stdOrthonormalBasis ℝ K).repr.symm
  let N : Space k →ₗᵢ[ℝ] Space n := K.subtypeₗᵢ.comp D.toLinearIsometry
  let U := R.symm.toContinuousLinearMap.comp D.toContinuousLinearEquiv.toContinuousLinearMap
  let F := f.comp U
  have eu (u : Space k) : e (U u : X)=N u := congrArg (fun x : K => (x : Space n)) (R.apply_symm_apply (D u))
  have hC : IsCompact C := (isCompact_closedBall _ _).image e.continuous
  have hc : Convex ℝ C := (convex_closedBall _ _).linear_image e.toLinearMap
  have hsym (x) (hx : x ∈ C) : -x ∈ C := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨-v,by simpa using hv,map_neg e v⟩
  have hn : (interior C).Nonempty := by
    refine ⟨e 0,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact e.isOpenMap.image_mem_nhds (closedBall_mem_nhds _ zero_lt_one)
  have bF (u : Space k) (hu : N u ∈ C) : ‖F u‖ ≤ ‖f‖ := by
    obtain ⟨x,hx,he⟩ := hu
    have eq : x=(U u : X) := e.injective (he.trans (eu u).symm)
    have b : ‖U u‖ ≤ 1 := by simpa [eq] using hx
    exact (f.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left b (norm_nonneg f))
  obtain ⟨A,fixed,bds⟩ := extension_on_body N F hC hc hsym hn solid hv (norm_nonneg f) bF
  have dim : n-k=Module.finrank ℝ (X ⧸ E) := by
    have eq := E.finrank_quotient_add_finrank (R := ℝ)
    have de : Module.finrank ℝ E=k := R.toLinearEquiv.finrank_eq
    have dx : Module.finrank ℝ X=n := e.toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin
    omega
  refine ⟨A.comp e.toContinuousLinearMap,fun x => ?_,?_⟩
  · let u := D.symm (R x)
    have ux : U u=x := by change R.symm (D (D.symm (R x)))=x; simp
    change A (e (x:X))=f x
    rw [←ux,eu,fixed]; rfl
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    change ‖A (e x)‖ ≤ _
    have hm : e x ∈ C := ⟨x,by simpa using hx.le,rfl⟩
    simpa [dim] using bds _ hm
end Paper.Codimension
