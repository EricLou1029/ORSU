import Paper.LocalGraph

/-! The local graph lemma for the admissible covariance matrices in the paper. -/
noncomputable section
namespace Paper.LocalGraph
open Set PaperGeometry ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A C : Endom n} {v w : Fin n → Space n} {a c : Fin n → ℝ}

private theorem diag_quad {I : Type*} [Fintype I] (d : I → ℝ) (x : EuclideanSpace ℝ I) :
    ⟪coordDiag d x,x⟫=∑ i, d i*⟪(EuclideanSpace.basisFun I ℝ) i,x⟫^2 := by
  let b := EuclideanSpace.basisFun I ℝ
  rw [←b.sum_inner_mul_inner (coordDiag d x) x]
  apply Finset.sum_congr rfl; intro i _
  rw [real_inner_comm (b i) (coordDiag d x),Sylvester.diagonal_coord]
  change d i*⟪b i,x⟫*⟪b i,x⟫=d i*⟪b i,x⟫^2
  ring

private theorem diag_lower {I : Type*} [Fintype I] (d : I → ℝ) {l : ℝ} (h : ∀i,l≤d i)
    (x : EuclideanSpace ℝ I) : l*‖x‖^2≤⟪coordDiag d x,x⟫ := by
  rw [diag_quad,←(EuclideanSpace.basisFun I ℝ).sum_sq_inner_right x,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _))

private theorem diag_upper {I : Type*} [Fintype I] (d : I → ℝ) {l : ℝ} (h : ∀i,d i≤l)
    (x : EuclideanSpace ℝ I) : ⟪coordDiag d x,x⟫≤l*‖x‖^2 := by
  rw [diag_quad,←(EuclideanSpace.basisFun I ℝ).sum_sq_inner_right x,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _))

theorem coordinate_gap (d : ι → ℝ) (f : κ → ℝ) {a b : ℝ} (hd : ∀ i,a≤d i) (hf : ∀ j,f j≤b)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    (a-b)*‖X‖ ≤ ‖residual (coordDiag d) (coordDiag f) X‖ :=
  sylvester_gap _ _ _ (diag_lower _ hd) (diag_upper _ hf)

/-- The head coordinates of a full eigenframe realize precisely its leading space. -/
theorem head_range (hf : Orthonormal ℝ w) (k : Fin n) (idx : ι ⊕ κ ≃ Fin n)
    (hi : ∀ i,idx (.inl i) ≤ k) (hj : ∀ j,k < idx (.inr j)) :
    range (fun x : EuclideanSpace ℝ ι =>
      (frameSplit hf idx).symm (WithLp.toLp 2 (x,(0:EuclideanSpace ℝ κ))))=leadingSpan w k := by
  ext y
  let e := frameSplit hf idx
  constructor
  · rintro ⟨x,rfl⟩
    apply (mem_leadingSpan_iff hf k _).mpr
    intro t ht
    obtain ⟨j,rfl⟩ := idx.surjective t
    cases j with
    | inl i => exact ((hi i).not_gt ht).elim
    | inr i =>
      rw [←(frameSplit hf idx).inner_map_eq_flip,frameSplit_tail]
      change ⟪(0:EuclideanSpace ℝ ι),x⟫+⟪_,(0:EuclideanSpace ℝ κ)⟫=0; simp
  · intro hy
    have orth := (mem_leadingSpan_iff hf k y).mp hy
    have zeroTail : (e y).snd=0 := by
      apply (EuclideanSpace.basisFun κ ℝ).repr.injective
      ext j
      have h := orth _ (hj j)
      rw [←e.inner_map_map] at h
      change ⟪frameSplit hf idx (w (idx (.inr j))),e y⟫=0 at h
      rw [frameSplit_tail] at h
      change ⟪(0:EuclideanSpace ℝ ι),(e y).fst⟫+⟪(EuclideanSpace.basisFun κ ℝ) j,(e y).snd⟫=0 at h
      simpa [OrthonormalBasis.repr_apply_apply] using h
    refine ⟨(e y).fst,e.injective ?_⟩
    change e (e.symm _)=e y
    rw [e.apply_symm_apply]; apply WithLp.ofLp_injective 2; exact Prod.ext rfl zeroTail.symm

set_option maxRecDepth 2048 in
/-- J.1 forward direction, including the perturbed eigengap and the full leading-space
identity for an arbitrary admissible covariance and an arbitrary ordered eigenframe.
The tail indices start at j, usually the immediate successor of k. -/
theorem admissible_graph (hf : OrderedFrame A v a) (hw : OrderedFrame C w c) (hC : C.IsPositive)
    (k j : Fin n) (idx : ι ⊕ κ ≃ Fin n)
    (hi : ∀ i,idx (.inl i) ≤ k) (hj : ∀ i,j ≤ idx (.inr i)) (hkj : k<j)
    {δ : ℝ} (hδ : 0<δ) (hg : 2*δ<a k-a j) (hd : ‖C-A‖≤δ) :
    a k-a j-2*δ≤c k-c j ∧
    ∃ X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ,
      frameSplit hf.1 idx '' (leadingSpan w k : Set (Space n)) = range (graphVector X) ∧
      ‖X‖^2≤factor δ (a k-a j)-1 ∧
      ‖residual (coordDiag (fun i : ι => a (idx (.inl i))))
        (coordDiag (fun i : κ => a (idx (.inr i)))) X‖≤factor δ (a k-a j)*δ := by
  let e := frameSplit hf.1 idx
  let f := frameSplit hw.1 idx
  let R := f.symm.trans e
  let H := coordDiag (fun i : ι => a (idx (.inl i)))
  let L := coordDiag (fun i : κ => a (idx (.inr i)))
  let B := blockDiagonal H L
  let J := coordDiag (fun i : ι => c (idx (.inl i)))
  let K := coordDiag (fun i : κ => c (idx (.inr i)))
  let D := blockDiagonal J K
  let T := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (C.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have we (t : Fin n) : |c t-a t|≤δ := (orderedFrame_weyl hw hf t).trans hd
  have lo : a k-δ ≤ c k := by linarith [abs_le.mp (we k) |>.1]
  have up : c j ≤ a j+δ := by linarith [abs_le.mp (we j) |>.2]
  refine ⟨by linarith,?_⟩
  have eq (z) : T (R z)=R (D z) := by
    change e (C (e.symm (e (f.symm z))))=e (f.symm (D z))
    rw [e.symm_apply_apply]
    apply congrArg e; apply f.injective; rw [f.apply_symm_apply]
    change frameSplit hw.1 idx (C (f.symm z))=D z
    rw [frameSplit_diagonal hw]
    change D (f (f.symm z))=D z; rw [f.apply_symm_apply]
  have sy : T.IsSymmetric := by
    intro x y
    change ⟪e (C (e.symm x)),y⟫=⟪x,e (C (e.symm y))⟫
    rw [e.inner_map_eq_flip]; exact (hC.isSymmetric _ _).trans (e.symm.inner_map_eq_flip _ _)
  have dist : ‖T-B‖≤δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hδ.le
    intro z
    have he : (T-B) z=e ((C-A) (e.symm z)) := by
      change e (C (e.symm z))-B z=e (C (e.symm z)-A (e.symm z))
      rw [map_sub,frameSplit_diagonal hf]
      change _=e (C (e.symm z))-B (e (e.symm z)); rw [e.apply_symm_apply]
    rw [he,e.norm_map]
    exact ((C-A).le_opNorm _).trans (by rw [e.symm.norm_map]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  obtain ⟨X,hr,hs,hx⟩ := graph_of_split H L T R hδ hg sy dist
    (diag_lower _ (fun i => hf.2.1 (hi i))) (diag_upper _ (fun i => hf.2.1 (hj i)))
    (fun x => by
      rw [eq,R.inner_map_map]; change _≤⟪J x,x⟫+⟪K 0,0⟫
      simpa using diag_lower _ (fun i => lo.trans (hw.2.1 (hi i))) x)
    (fun y => by
      rw [eq,R.inner_map_map]; change ⟪J 0,0⟫+⟪K y,y⟫≤_
      simpa using diag_upper _ (fun i => (hw.2.1 (hj i)).trans up) y)
    (fun x => by
      refine ⟨J x,?_⟩; rw [eq]; apply congrArg R
      apply WithLp.ofLp_injective 2; exact Prod.ext rfl (K.map_zero))
  refine ⟨X,?_,hs,hx⟩
  rw [←hr,←head_range hw.1 k idx hi (fun i => hkj.trans_le (hj i)),←range_comp]; rfl

end Paper.LocalGraph
