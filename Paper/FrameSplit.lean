import Paper.CovarianceGraph
import Paper.WeightedSylvester
import Paper.Plateau

/-! Spectral head and tail coordinates, with arbitrary repeated cutoff eigenvalues. -/
noncomputable section
namespace Paper
open Set PaperGeometry ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

abbrev coordDiag {I : Type*} [Fintype I] (c : I → ℝ) :=
  Sylvester.diagonal (EuclideanSpace.basisFun I ℝ) c

def frameSplit (hv : Orthonormal ℝ v) (idx : ι ⊕ κ ≃ Fin n) :
    Space n ≃ₗᵢ[ℝ] HilbertPair (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
  (frameBasis hv).equiv ((EuclideanSpace.basisFun ι ℝ).prod (EuclideanSpace.basisFun κ ℝ)) idx.symm

theorem frameSplit_head (hv : Orthonormal ℝ v) (idx : ι ⊕ κ ≃ Fin n) (i : ι) :
    frameSplit hv idx (v (idx (.inl i))) =
      WithLp.toLp 2 ((EuclideanSpace.basisFun ι ℝ) i,(0 : EuclideanSpace ℝ κ)) := by
  unfold frameSplit
  rw [← frameBasis_apply hv (idx (.inl i)),OrthonormalBasis.equiv_apply_basis,Equiv.symm_apply_apply,
    OrthonormalBasis.prod_apply]
  rfl

theorem frameSplit_tail (hv : Orthonormal ℝ v) (idx : ι ⊕ κ ≃ Fin n) (i : κ) :
    frameSplit hv idx (v (idx (.inr i))) =
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ ι),(EuclideanSpace.basisFun κ ℝ) i) := by
  unfold frameSplit
  rw [← frameBasis_apply hv (idx (.inr i)),OrthonormalBasis.equiv_apply_basis,Equiv.symm_apply_apply,
    OrthonormalBasis.prod_apply]
  rfl

theorem frameSplit_diagonal (hf : OrderedFrame A v a) (idx : ι ⊕ κ ≃ Fin n) (y : Space n) :
    frameSplit hf.1 idx (A y) =
      blockDiagonal (coordDiag (fun i : ι => a (idx (.inl i))))
        (coordDiag (fun j : κ => a (idx (.inr j)))) (frameSplit hf.1 idx y) := by
  let e := frameSplit hf.1 idx
  let H := coordDiag (fun i : ι => a (idx (.inl i)))
  let L := coordDiag (fun j : κ => a (idx (.inr j)))
  have eq : e.toLinearMap.comp A.toLinearMap = (blockDiagonal H L).toLinearMap.comp e.toLinearMap := by
    apply (frameBasis hf.1).toBasis.ext
    intro j
    simp only [OrthonormalBasis.coe_toBasis,frameBasis_apply]
    change e (A (v j)) = blockDiagonal H L (e (v j))
    obtain ⟨i,rfl⟩ := idx.surjective j
    rw [hf.2.2,map_smul]
    cases i with
    | inl i =>
      change _ • frameSplit hf.1 idx _ = blockDiagonal H L (frameSplit hf.1 idx _)
      rw [frameSplit_head]
      apply WithLp.ofLp_injective 2
      change (a (idx (.inl i)) • (EuclideanSpace.basisFun ι ℝ i),(a (idx (.inl i))) • 0) =
        (H (EuclideanSpace.basisFun ι ℝ i),L 0)
      rw [map_zero,smul_zero]; simp [H,coordDiag,Sylvester.diagonal_basis]
    | inr j =>
      change _ • frameSplit hf.1 idx _ = blockDiagonal H L (frameSplit hf.1 idx _)
      rw [frameSplit_tail]
      apply WithLp.ofLp_injective 2
      change (a (idx (.inr j)) • 0,a (idx (.inr j)) • (EuclideanSpace.basisFun κ ℝ j)) =
        (H 0,L (EuclideanSpace.basisFun κ ℝ j))
      rw [map_zero,smul_zero]; simp [L,coordDiag,Sylvester.diagonal_basis]
  exact LinearMap.congr_fun eq y

theorem frameSplit_head_witness (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) (idx : ι ⊕ κ ≃ Fin n) (hi : ∀ i : ι, a k ≤ a (idx (.inl i)))
    (d : EuclideanSpace ℝ ι) :
    ∃ w c, OrderedFrame A w c ∧
      (frameSplit hf.1 idx).symm (WithLp.toLp 2 (d,0)) ∈ leadingSpan w k := by
  apply (union_leading_spaces_eq hA hf k _).mpr
  intro j hj
  obtain ⟨i,rfl⟩ := idx.surjective j
  cases i with
  | inl i => exact ((hi i).not_gt hj).elim
  | inr i =>
    rw [← (frameSplit hf.1 idx).inner_map_eq_flip,frameSplit_tail]
    change ⟪(0 : EuclideanSpace ℝ ι),d⟫ + ⟪(EuclideanSpace.basisFun κ ℝ) i,0⟫ = 0
    simp

end Paper
