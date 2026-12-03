import Paper.SelectionExamples
import Paper.EllipsoidOuter

/-! Realization of the non-nesting pencil by the stated uncertain-covariance model. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice JointOuter Real
open scoped RealInnerProductSpace

theorem coordinate_adjoint (d : Fin n → ℝ) : (coordDiag d).adjoint=coordDiag d :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (coordDiag_symmetric d))

theorem non_nested_model :
    let A := coordDiag ![(0:ℝ),1,1]
    let a := ![(1:ℝ),1,0]
    let v := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap (0:Fin 3) 2)
    let B := ellipsoidBeta a 0 (1/4)
    let D := spectralDeficit v a 0
    let W := recoveryWeight D B (1/4)
    let R := recoveryRadius B 1
    let O := coordDiag ![(0:ℝ),√(5/2),√(5/2)]
    A.IsPositive ∧ OrderedFrame A v a ∧ B=2 ∧ R^2=1+2/√3 ∧
      W=coordDiag ![1+8/√3,1,1] ∧ O.adjoint.comp O=coordDiag ![(0:ℝ),5/2,5/2] ∧
      ∀ θ, pencil W O R 1 θ=coordDiag (dimensionExample θ) := by
  intro A a v B D W R O
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have vi (i : Fin 3) : v i=e ((Equiv.swap (0:Fin 3) 2).symm i) := OrthonormalBasis.reindex_apply ..
  have Apos : A.IsPositive := ContinuousLinearMap.isPositive_sum _ (fun i _ =>
    (InnerProductSpace.isPositive_rankOne_self (𝕜:=ℝ) (e i)).smul_of_nonneg
      (show 0≤![(0:ℝ),1,1] i by fin_cases i <;> norm_num))
  have order : OrderedFrame A v a := by
    refine ⟨v.orthonormal,?_,?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [a]
    · intro i
      rw [vi]
      rw [show A=coordDiag ![(0:ℝ),1,1] from rfl,Sylvester.diagonal_basis]
      have eq : ![(0:ℝ),1,1] ((Equiv.swap (0:Fin 3) 2).symm i)=a i := by
        fin_cases i <;> norm_num [a,Equiv.swap_apply_def,Equiv.symm_swap] <;> rfl
      rw [eq]
  have hb : B=2 := by
    have deep : ellipsoidDeep a 0 (1/4)={2} := by ext i; fin_cases i <;> norm_num [ellipsoidDeep,a] <;> decide
    dsimp only [B,ellipsoidBeta]; rw [deep]; norm_num [Sylvester.beta,Sylvester.toeplitzCoeff]
  have hr : R^2=1+2/√3 := by dsimp [R,recoveryRadius]; rw [hb,one_mul,Real.sq_sqrt (by positivity)]
  have DD : D=coordDiag ![(1:ℝ),0,0] := by
    apply ContinuousLinearMap.ext; intro x
    rw [←v.sum_repr' x]
    simp only [map_sum,map_smul]
    apply Finset.sum_congr rfl; intro i _
    have eq : D (v i)=coordDiag ![(1:ℝ),0,0] (v i) := by
      rw [show D=spectralDeficit v a 0 from rfl,spectralDeficit_eigen v.orthonormal]
      rw [vi]
      rw [Sylvester.diagonal_basis]
      have eq : max (a 0-a i) 0=![(1:ℝ),0,0] ((Equiv.swap (0:Fin 3) 2).symm i) := by
        fin_cases i <;> norm_num [a,Equiv.swap_apply_def,Equiv.symm_swap] <;> rfl
      rw [eq]
    rw [eq]
  have weight : W=coordDiag ![1+8/√3,1,1] := by
    dsimp only [W,recoveryWeight]; rw [DD,hb,coordinate_adjoint]
    ext x i
    change x i + (√3*2*(1/4)^2)⁻¹*(coordDiag ![(1:ℝ),0,0] (coordDiag ![(1:ℝ),0,0] x)) i=_
    simp only [diagonal_coordinate]; fin_cases i <;> simp; ring
  have obs : O.adjoint.comp O=coordDiag ![(0:ℝ),5/2,5/2] := by
    dsimp only [O]; rw [coordinate_adjoint]
    ext x i; change (coordDiag _ (coordDiag _ x)) i=_
    simp only [diagonal_coordinate]; fin_cases i <;> simp [←mul_assoc,←sq,div_pow]
  refine ⟨Apos,order,hb,hr,weight,obs,fun θ => ?_⟩
  rw [pencil,weight,obs,hr]
  ext x i
  change (θ/(1+2/√3))*(coordDiag ![1+8/√3,1,1] x) i + ((1-θ)/1^2)*(coordDiag ![(0:ℝ),5/2,5/2] x) i=_
  simp only [diagonal_coordinate]; fin_cases i <;> simp [dimensionExample] <;> ring
end Paper.Target
