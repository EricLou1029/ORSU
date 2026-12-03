import Paper.FixedFiniteLower

/-! The exact spectral spread and Appendix J finite-radius lower bound in the original charts. -/
noncomputable section
namespace Paper.FixedExperiment
open Set ScalarPrice PaperGeometry LocalGraph Sylvester
open scoped RealInnerProductSpace
variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem shift_diagonal {I : Type*} [Fintype I] (d : I → ℝ) (q : ℝ) :
    coordDiag d=coordDiag (fun i => d i-q)+q • ContinuousLinearMap.id ℝ _ := by
  let b := EuclideanSpace.basisFun I ℝ
  apply ContinuousLinearMap.ext; intro x
  apply b.repr.injective; ext j
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]
  change ⟪b j,diagonal b d x⟫=⟪b j,diagonal b (fun i => d i-q) x+q • x⟫
  rw [inner_add_right,real_inner_smul_right,diagonal_coord,diagonal_coord]; ring

theorem residual_spread (h : ι → ℝ) (l : κ → ℝ) {lo hi : ℝ} (ordered : lo≤hi)
    (hh : ∀ i,h i∈Icc lo hi) (hl : ∀ i,l i∈Icc lo hi)
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    ‖LocalGraph.residual (coordDiag h) (coordDiag l) X‖≤(hi-lo)*‖X‖ := by
  let q := (hi+lo)/2
  let B := (hi-lo)/2
  have bp : 0≤B := by dsimp [B]; linarith
  have hc := norm_diagonal_le (EuclideanSpace.basisFun ι ℝ) (fun i => h i-q) bp (fun i => by
    apply abs_le.mpr; obtain ⟨low,high⟩ := hh i; dsimp [q,B]; constructor <;> linarith)
  have lc := norm_diagonal_le (EuclideanSpace.basisFun κ ℝ) (fun i => l i-q) bp (fun i => by
    apply abs_le.mpr; obtain ⟨low,high⟩ := hl i; dsimp [q,B]; constructor <;> linarith)
  let U := coordDiag (fun i => h i-q)
  let W := coordDiag (fun i => l i-q)
  have eq : LocalGraph.residual (coordDiag h) (coordDiag l) X=X.comp U-W.comp X := by
    rw [shift_diagonal h q,shift_diagonal l q]; apply ContinuousLinearMap.ext; intro y
    change X (U y+q • y)-(W (X y)+q • X y)=X (U y)-W (X y)
    rw [map_add,map_smul]; abel
  rw [eq]
  apply (norm_sub_le _ _).trans
  have left := (X.opNorm_comp_le U).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg X))
  have right := (W.opNorm_comp_le X).trans (mul_le_mul_of_nonneg_right lc (norm_nonneg X))
  exact (add_le_add left right).trans_eq (by dsimp [B]; ring)

def firstIndex (k : Fin n) : Fin n := ⟨0,by have := k.isLt; omega⟩
def finalIndex (k : Fin n) : Fin n := ⟨n-1,by have := k.isLt; omega⟩

theorem covariance_finite_unrestricted_lower {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
    (hA : A.IsPositive) (hf : OrderedFrame A v a) (k j : Fin n) (idx : ι ⊕ κ ≃ Fin n)
    (hi : ∀ i,idx (.inl i)≤k) (hj : ∀ i,j ≤ idx (.inr i)) (hkj : k<j)
    {M δ ν : ℝ} (hM : 0<M) (hδ : 0<δ) (hg : 2*δ<a k-a j) (hν : 0≤ν)
    {N G : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace N] [MeasurableSpace G]
    (O : Space n →L[ℝ] N) (T : Space n →L[ℝ] G) :
    let c := covarianceGeometry hA hf k j idx hi hj hkj hM (show a j<a k by linarith)
    let e := frameSplit hf.1 idx
    let O' := O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let T' := T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let spread := (a (firstIndex k)-a (finalIndex k))/c.gap
    δ*kernelCoefficient c O' T' ν/finiteFactor spread (correction c O' ν δ) (δ/c.gap) ≤
      VectorRisk.risk (covarianceClass A k δ M) O T (ν*δ) := by
  dsimp only
  let c := covarianceGeometry hA hf k j idx hi hj hkj hM (show a j<a k by linarith)
  let lo := a (finalIndex k)
  let top := a (firstIndex k)
  have box (i : Fin n) : a i∈Icc lo top := ⟨hf.2.1 (show i≤finalIndex k by change i.val≤n-1; omega),
    hf.2.1 (show firstIndex k ≤ i from Nat.zero_le _)⟩
  have gp : 0<a k-a j := by linarith
  have one : 1≤(top-lo)/c.gap := by
    apply (one_le_div (show 0<c.gap from gp)).mpr
    change a k-a j≤top-lo
    linarith [(box k).2,(box j).1]
  have cap (Y) : ‖LocalGraph.residual c.H c.L Y‖≤((top-lo)/c.gap)*c.gap*‖Y‖ := by
    rw [div_mul_cancel₀ _ c.gap_pos.ne']
    exact residual_spread _ _ ((box k).1.trans (box k).2)
      (fun i => box (idx (.inl i))) (fun i => box (idx (.inr i))) Y
  have inh : Nonempty ι := by
    obtain ⟨s,eq⟩ := idx.surjective k; cases s with
    | inl i => exact ⟨i⟩
    | inr i => exact False.elim (hkj.not_ge (eq ▸ hj i))
  obtain ⟨i⟩ := inh
  have unit : ∃ u : EuclideanSpace ℝ ι,‖u‖=c.M := by
    refine ⟨c.M • (EuclideanSpace.basisFun ι ℝ) i,?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos c.amplitude_pos,(EuclideanSpace.basisFun ι ℝ).orthonormal.norm_eq_one,mul_one]
  let e := frameSplit hf.1 idx
  have res := finite_unrestricted_lower c (O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) one hν hδ hg unit cap
  simpa only [c,covarianceGeometry,e,lo,top,risk_image] using res
end Paper.FixedExperiment
