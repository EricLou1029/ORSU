import Paper.MomentZero

/-! A simultaneous covariance and weighted extension certificate for finite-codimension extension. -/
noncomputable section
namespace Paper.Codimension
open Set ScalarPrice Target Moment
open scoped RealInnerProductSpace
variable {n m p : ℕ}

/-- The primal Gaussian covariance, a linear extension, and common nonnegative coordinate
weights, with exact matching of the trace objective and the dual unit-ball bound. -/
theorem extension_certificate (N : Space m →ₗᵢ[ℝ] Space n) (F : Space m →L[ℝ] Space p)
    {C : Set (Space n)} (hC : IsCompact C) (hc : Convex ℝ C) (hs : ∀ x ∈ C, -x ∈ C)
    (hn : (interior C).Nonempty) (solid : ∀ x ∈ C, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) → y ∈ C)
    (hv : Convex ℝ (coordinateSquares C)) :
    ∃ (V : Endom m) (A : Space n →L[ℝ] Space p) (w : Fin n → ℝ),
      V.IsPositive ∧ squareMoment N.toContinuousLinearMap V ∈ coordinateSquares C ∧
      (∀ u, A (N u)=F u) ∧ (∀ i, 0 ≤ w i) ∧
      (∀ x, ‖A x‖^2 ≤ ∑ i, w i*(x i)^2) ∧
      (∀ x ∈ C, ∑ i, w i*(x i)^2 ≤ gramTrace F V) := by
  obtain ⟨a,ha⟩ := hC.bddAbove_image continuous_norm.continuousOn
  let M := |a|+1
  have hM : 0 < M := by dsimp [M]; positivity
  have amp (x : Space n) (hx : x ∈ C) : ‖x‖ ≤ M := by
    have hh := ha (mem_image_of_mem (fun x : Space n => ‖x‖) hx)
    dsimp [M]; linarith only [hh,le_abs_self a]
  let J := ContinuousLinearMap.id ℝ (Space n)
  let T := F.comp N.toContinuousLinearMap.adjoint
  have nleft (u : Space m) : N.toContinuousLinearMap.adjoint (N u)=u :=
    DFunLike.congr_fun N.adjoint_comp_self u
  have TN (u : Space m) : T (N u)=F u := by change F (N.toContinuousLinearMap.adjoint (N u))=_; rw [nleft]
  have eqT : T.comp N.toContinuousLinearMap = F := ContinuousLinearMap.ext (fun u => TN u)
  let B := coordinateSquares C
  let pool := gramTrace (T.comp N.toContinuousLinearMap) '' reducedSet N J B M
  obtain ⟨hmax,hmin⟩ := reduced_duality N J T hC hc hs hn solid hv hM
  obtain ⟨V,hV,hscore⟩ := hmax.1
  obtain ⟨q,hq,hvalue⟩ := hmin.1
  let H := priorOperator J (noNoise q)
  let A := compressedCorrection N.toContinuousLinearMap H T
  let w := fun i => q.1+q.2 i
  have dom (u : Space m) : ‖T (N u)‖^2 ≤ ⟪N u,H (N u)⟫ := by
    have e := hq.2.2.inner_nonneg_right u
    change 0 ≤ ⟪u,N.toContinuousLinearMap.adjoint (H (N u)) -
      (T.comp N.toContinuousLinearMap).adjoint (T (N u))⟫ at e
    rw [inner_sub_right,N.toContinuousLinearMap.adjoint_inner_right,
      (T.comp N.toContinuousLinearMap).adjoint_inner_right] at e
    change 0 ≤ ⟪N u,H (N u)⟫-⟪T (N u),T (N u)⟫ at e
    rwa [real_inner_self_eq_norm_sq,sub_nonneg] at e
  obtain ⟨fixed,energy⟩ := correction_spec N.toContinuousLinearMap H T
    (priorOperator_positive J _ hq.1 hq.2.1) dom
  have ray (x : Space n) : ⟪x,H x⟫ = ∑ i,w i*(x i)^2 := by
    rw [show H=priorOperator J (noNoise q) from rfl,priorOperator_form,EuclideanSpace.real_norm_sq_eq]
    simp [w,noNoise,J,Finset.mul_sum,add_mul,Finset.sum_add_distrib]
  refine ⟨V,A,w,hV.1,hV.2.2,fun u => (fixed u).trans (TN u),fun i => add_nonneg hq.1 (hq.2.1 i),
    fun x => (energy x).trans_eq (ray x),?_⟩
  intro x hx
  have bmem : (fun i => (x i)^2) ∈ B := ⟨x,hx,rfl⟩
  have cost := (featureBudget_le_iff (coordinateSquares_compact hC) ⟨_,bmem⟩ (noNoise q) M 0
    (reducedCost B M q)).mpr (by simp [reducedCost,noNoise,B]) _ bmem
  rw [←ray,priorOperator_form]
  have amp' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM.le).mpr (amp x hx)) hq.1
  have eq : reducedCost B M q=gramTrace F V := by rw [←eqT]; exact hvalue.trans hscore.symm
  rw [←eq]
  simp only [featureBudget,noNoise,zero_mul,add_zero] at cost ⊢
  exact (add_le_add amp' le_rfl).trans cost
end Paper.Codimension
