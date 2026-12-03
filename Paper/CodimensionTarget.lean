import Paper.MomentReduction

/-! The target-dimension bound for the same moment optimum used in the quotient estimate. -/
noncomputable section
namespace Paper.Codimension
open Set ScalarPrice Target Moment
open scoped RealInnerProductSpace
variable {n m p : ℕ}

theorem moment_target_bound (N : Space m →ₗᵢ[ℝ] Space n) (F : Space m →L[ℝ] Space p)
    {C : Set (Space n)} (solid : ∀ x ∈ C, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) → y ∈ C)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ u, N u ∈ C → ‖F u‖ ≤ L)
    (V : Endom m) (hp : V.IsPositive) (hm : squareMoment N.toContinuousLinearMap V ∈ coordinateSquares C) :
    Real.sqrt (gramTrace F V) ≤ Real.sqrt p * L := by
  obtain ⟨P,hP⟩ := psd_root V hp
  let A := F.comp P.adjoint
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let σ : Space n := WithLp.toLp 2 (fun i => Real.sqrt (squareMoment N.toContinuousLinearMap V i))
  have mem : σ ∈ C := ((coordinateSquares_sqrt solid _).mp hm).2
  have marg (i) : σ i=‖P (N.toContinuousLinearMap.adjoint (b i))‖ := by
    change Real.sqrt (squareMoment N.toContinuousLinearMap V i)=_
    rw [squareMoment_diagonal]
    change Real.sqrt ⟪b i,N.toContinuousLinearMap (V (N.toContinuousLinearMap.adjoint (b i)))⟫ = _
    rw [←N.toContinuousLinearMap.adjoint_inner_left,←hP]
    change Real.sqrt ⟪N.toContinuousLinearMap.adjoint (b i),P.adjoint (P (N.toContinuousLinearMap.adjoint (b i)))⟫=_
    rw [P.adjoint_inner_right,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have bA : ‖A‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hL
    intro x hx
    apply hf _ (solid σ mem _ (fun i => ?_))
    have eq : (N (P.adjoint x)) i=⟪P (N.toContinuousLinearMap.adjoint (b i)),x⟫ := by
      rw [←P.adjoint_inner_right,N.toContinuousLinearMap.adjoint_inner_left]
      simp [b,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
    change |(N (P.adjoint x)) i| ≤ |σ i|
    rw [eq,marg,abs_of_nonneg (norm_nonneg _)]
    simpa [hx] using abs_real_inner_le_norm (P (N.toContinuousLinearMap.adjoint (b i))) x
  let I := ContinuousLinearMap.id ℝ (Space m)
  have lift : momentLift P.adjoint I = V := by simp [momentLift,I,hP]
  have geq : gramTrace F V = gramTrace A I := lift ▸ gramTrace_lift P.adjoint F I ContinuousLinearMap.isPositive_id
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  have eq : gramTrace A I = ∑ i, ‖A.adjoint (e i)‖^2 := by
    change LinearMap.trace ℝ (Space m) (A.adjoint.toLinearMap.comp A.toLinearMap)=_
    rw [LinearMap.trace_comp_comm',LinearMap.trace_eq_sum_inner _ e]
    apply Finset.sum_congr rfl; intro i _
    change ⟪e i,A (A.adjoint (e i))⟫=_
    rw [←A.adjoint_inner_left,real_inner_self_eq_norm_sq]
  apply Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hL,?_⟩
  rw [geq,eq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc _ ≤ ∑ _i : Fin p,L^2 := by
              apply Finset.sum_le_sum
              intro i _
              apply (sq_le_sq₀ (norm_nonneg _) hL).mpr
              apply (A.adjoint.le_opNorm _).trans
              simpa [e.orthonormal.norm_eq_one] using bA
       _ = _ := by simp
end Paper.Codimension
