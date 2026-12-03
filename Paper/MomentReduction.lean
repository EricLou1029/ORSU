import Paper.MomentZero

/-! Exact equivalence of the uncompressed noiseless moment set with its kernel reduction. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target
variable {n d s : ℕ} {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def momentLift (A : Space d →L[ℝ] Space n) : Endom d →ₗ[ℝ] Endom n where
  toFun U := A.comp (U.comp A.adjoint)
  map_add' U V := by simp [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
  map_smul' a U := by simp

theorem momentLift_rankOne (A : Space d →L[ℝ] Space n) (x : Space d) :
    momentLift A (InnerProductSpace.rankOne ℝ x x)=InnerProductSpace.rankOne ℝ (A x) (A x) := by
  simp [momentLift,InnerProductSpace.rankOne_comp,InnerProductSpace.comp_rankOne]

theorem gramTrace_lift (A : Space d →L[ℝ] Space n) (T : Space n →L[ℝ] G)
    (U : Endom d) (hp : U.IsPositive) : gramTrace T (momentLift A U)=gramTrace (T.comp A) U := by
  rw [psd_decomposition U hp]
  simp [map_sum,momentLift_rankOne,gramTrace_rankOne]

theorem squareMoment_lift (A : Space d →L[ℝ] Space n) (J : Space n →L[ℝ] Space s)
    (U : Endom d) (hp : U.IsPositive) : squareMoment J (momentLift A U)=squareMoment (J.comp A) U := by
  rw [psd_decomposition U hp]
  ext i
  simp [map_sum,momentLift_rankOne,Finset.sum_apply,Pi.smul_apply,squareMoment_rankOne]

theorem traceVal_lift_isometry (N : Space d →ₗᵢ[ℝ] Space n) (U : Endom d) (hp : U.IsPositive) :
    traceVal (momentLift N.toContinuousLinearMap U)=traceVal U := by
  rw [psd_decomposition U hp]
  simp [map_sum,momentLift_rankOne,traceVal_rankOne]

/-- Every positive moment of zero observation energy is exactly its own kernel compression lifted back. -/
theorem zero_moment_supported (N : Space d →ₗᵢ[ℝ] Space n) (O : Space n →L[ℝ] F)
    (hr : N.toLinearMap.range=O.toLinearMap.ker) (V : Endom n) (hp : V.IsPositive) (ho : gramTrace O V ≤ 0) :
    momentLift N.toContinuousLinearMap (momentLift N.toContinuousLinearMap.adjoint V) = V := by
  classical
  let b := hp.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
  let a := hp.isSymmetric.eigenvalues finrank_euclideanSpace_fin
  have hrep : V=∑ i,a i • InnerProductSpace.rankOne ℝ (b i) (b i) := psd_decomposition V hp
  have hn (i) : 0 ≤ a i := hp.toLinearMap.nonneg_eigenvalues _ i
  rw [hrep] at ho ⊢
  simp only [map_sum,map_smul,gramTrace_rankOne,smul_eq_mul] at ho
  simp only [map_sum,map_smul,momentLift_rankOne]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : a i=0
  · ext x
    simp [hz,smul_apply]
  have hle := (Finset.single_le_sum (f := fun i => a i*‖O (b i)‖^2)
    (fun i _ => mul_nonneg (hn i) (sq_nonneg _)) (Finset.mem_univ i)).trans ho
  have ho' : O (b i)=0 := by
    have z := nonpos_of_mul_nonpos_right hle (lt_of_le_of_ne (hn i) (Ne.symm hz))
    exact norm_eq_zero.mp (by nlinarith only [z])
  have mem : b i ∈ N.toLinearMap.range := hr.symm ▸ (show b i ∈ O.toLinearMap.ker from ho')
  obtain ⟨u,hu⟩ := mem
  have nu : N.toContinuousLinearMap.adjoint (N u)=u := DFunLike.congr_fun N.adjoint_comp_self u
  rw [←hu]
  change a i • InnerProductSpace.rankOne ℝ (N (N.toContinuousLinearMap.adjoint (N u)))
    (N (N.toContinuousLinearMap.adjoint (N u)))=_
  rw [nu]
  rfl

/-- Noiseless full SDP and reduced SDP have identical attainable objective values. -/
theorem zero_scores_eq (N : Space d →ₗᵢ[ℝ] Space n) (J : Space n →L[ℝ] Space s)
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) (hr : N.toLinearMap.range=O.toLinearMap.ker)
    (B : Set (Fin s → ℝ)) (M : ℝ) :
    gramTrace T '' primalSet J O B M 0 =
      gramTrace (T.comp N.toContinuousLinearMap) '' reducedSet N J B M := by
  let A := N.toContinuousLinearMap
  have transport (U : Endom d) (hp : U.IsPositive) :
      momentLift A U ∈ primalSet J O B M 0 ↔ U ∈ reducedSet N J B M := by
    have hO : O.comp A = 0 := by
      ext u
      have mem : N u ∈ O.toLinearMap.ker := hr ▸ (show N u ∈ N.toLinearMap.range from ⟨u,rfl⟩)
      exact mem
    change ( (momentLift A U).IsPositive ∧ _ ∧ _ ∧ _ ) ↔ _
    rw [traceVal_lift_isometry N U hp,gramTrace_lift A O U hp,hO,squareMoment_lift A J U hp]
    have hL : (momentLift A U).IsPositive := hp.conj_adjoint A
    simp [reducedSet,hL,hp,gramTrace,tracePair,A]
  ext r
  constructor
  · rintro ⟨V,hV,rfl⟩
    let U := momentLift A.adjoint V
    have hp : U.IsPositive := hV.1.conj_adjoint A.adjoint
    have eq : momentLift A U=V := zero_moment_supported N O hr _ hV.1 (by simpa using hV.2.2.1)
    refine ⟨U,(transport U hp).mp (eq.symm ▸ hV),?_⟩
    rw [←gramTrace_lift A T U hp,eq]
  · rintro ⟨U,hU,rfl⟩
    exact ⟨_,(transport U hU.1).mpr hU,gramTrace_lift A T U hU.1⟩
end Paper.Moment
