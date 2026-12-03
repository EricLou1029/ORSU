import Paper.JointOuterLifts
import Paper.JointOuterBody
import Paper.FrameSplit

/-! Finite simultaneous matrix witnesses and the intrinsic graph model
in the original nominal eigenframe. -/
noncomputable section
namespace Paper.JointOuter
open ExactLifts ScalarPrice PaperGeometry Matrix Set
open scoped RealInnerProductSpace
variable {n r s : ℕ}

def gapMatrix (a : Vec r) (b : Vec s) : Mat s r := fun j i => a i-b j

def action (W : Mat s r) : Space r →L[ℝ] Space s := W.toEuclideanLin.toContinuousLinearMap

theorem action_coord (W : Mat s r) (x : Space r) (j) : (action W x) j = (W*ᵥx.ofLp) j := rfl

theorem diagonal_coordinate (a : Vec r) (x : Space r) (i) : (coordDiag a x) i=a i*x i := by
  simpa [coordDiag,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using
    Sylvester.diagonal_coord (EuclideanSpace.basisFun (Fin r) ℝ) a i x

theorem residual_action (W : Mat s r) (a : Vec r) (b : Vec s) :
    action (residual (gapMatrix a b) W) = (action W).comp (coordDiag a) - (coordDiag b).comp (action W) := by
  ext x j
  change (action (residual (gapMatrix a b) W) x) j=(action W (coordDiag a x)) j-(coordDiag b (action W x)) j
  simp only [diagonal_coordinate,action_coord,mulVec,dotProduct,residual,hadamard_apply,gapMatrix]
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem opBody_iff_tailFactors (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (a : Vec r) (b : Vec s) {δ M : ℝ} (hδ : 0≤δ) (hM : 0≤M) (x : Space n) :
    x ∈ opBody e (coordDiag a) (coordDiag b) δ M ↔ ‖x‖≤M ∧
      (e x).snd.ofLp ∈ tailFactors (gapMatrix a b) (2*δ) M := by
  have pos : 0 ≤ 2*δ := by positivity
  constructor
  · rintro ⟨hm,X,d,hX,hr,hd,he⟩
    let W := Matrix.toEuclideanLin.symm X.toLinearMap
    have eq : action W=X := by
      apply ContinuousLinearMap.ext; intro y
      exact LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply X.toLinearMap) y
    refine ⟨hm,W,d.ofLp,(contraction_iff_opNorm _ zero_le_one).mpr (by change ‖action W‖≤1; rwa [eq]),
      (contraction_iff_opNorm _ pos).mpr ?_,?_,?_⟩
    · change ‖action _‖≤_; rw [residual_action,eq]; exact hr
    · rw [←EuclideanSpace.real_norm_sq_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hd 2
    · change (action W d).ofLp=_
      rw [eq,he]
  · rintro ⟨hm,W,d,hW,hR,hd,he⟩
    refine ⟨hm,action W,WithLp.toLp 2 d,(contraction_iff_opNorm _ zero_le_one).mp hW,?_,?_,?_⟩
    · rw [←residual_action]; exact (contraction_iff_opNorm _ pos).mp hR
    · apply le_of_sq_le_sq _ hM; rw [EuclideanSpace.real_norm_sq_eq]; exact hd
    · apply WithLp.ofLp_injective 2; exact he

/-- A partition of the rows of any ordered frame at its actual cutoff. -/
theorem exists_head_tail_indices (a : Fin n → ℝ) (k : Fin n) :
    ∃ (r s : ℕ) (idx : Fin r ⊕ Fin s ≃ Fin n),
      (∀ i, a k ≤ a (idx (.inl i))) ∧ (∀ j, a (idx (.inr j)) < a k) := by
  classical
  let P := fun i : Fin n => a k ≤ a i
  let U := {i : Fin n // P i}
  let V := {i : Fin n // ¬P i}
  let idx := ((Fintype.equivFin U).symm.sumCongr (Fintype.equivFin V).symm).trans (Equiv.sumCompl P)
  exact ⟨_,_,idx,fun i => ((Fintype.equivFin U).symm i).property,
    fun j => lt_of_not_ge ((Fintype.equivFin V).symm j).property⟩

theorem frameSplit_sandwich {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
    (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, a k ≤ a (idx (.inl i)))
    (ht : ∀ j, a (idx (.inr j)) < a k) {δ M : ℝ} :
    let C := opBody (frameSplit hf.1 idx) (coordDiag (fun i => a (idx (.inl i))))
      (coordDiag (fun j => a (idx (.inr j)))) δ M
    covarianceClass A k δ M ⊆ C ∧ ∀ x ∈ C,
      (3:ℝ)⁻¹ • x ∈ halfDiff (covarianceClass A k δ M) := by
  refine ⟨covariance_subset_opBody hA hf k _ _ _ (frameSplit_diagonal hf idx) ?_,
    fun _ => opBody_third_mem_halfDiff hA k _ _ _ (frameSplit_diagonal hf idx)
      (frameSplit_head_witness hA hf k idx hh)⟩
  intro i hi
  obtain ⟨p,rfl⟩ := idx.surjective i
  cases p with
  | inl q => rw [frameSplit_head]; rfl
  | inr q => exact ((not_lt_of_ge (hf.2.1 hi)) (ht q)).elim

end Paper.JointOuter
