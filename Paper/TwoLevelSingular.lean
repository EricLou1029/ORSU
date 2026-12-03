import Paper.Ellipsoid
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Smallest observation gain of a subspace and its attaining singular vector. -/
noncomputable section
namespace Paper.TwoLevel
open Set Metric ScalarPrice
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def gain (B : E →L[ℝ] F) : ℝ := sInf ((fun v : E => ‖B v‖) '' sphere 0 1)

theorem smallest_singular (B : E →L[ℝ] F) (hd : 0<Module.finrank ℝ E) :
    ∃ v : E, ‖v‖=1 ∧ ‖B v‖=gain B ∧
      B.adjoint (B v)=(gain B)^2 • v ∧ ∀ w : E,gain B*‖w‖≤‖B w‖ := by
  let T := B.adjoint.comp B
  have sym : T.toLinearMap.IsSymmetric := by
    intro z w
    change ⟪B.adjoint (B z),w⟫=⟪z,B.adjoint (B w)⟫
    rw [B.adjoint_inner_left,B.adjoint_inner_right]
  let m := Module.finrank ℝ E
  let e := sym.eigenvectorBasis (n:=m) rfl
  let a := sym.eigenvalues (n:=m) rfl
  let j : Fin m := ⟨m-1,by dsimp [m]; omega⟩
  let v := e j
  have last (i : Fin m) : a j≤a i := sym.eigenvalues_antitone rfl (show i≤j by
    change i.val≤m-1; omega)
  have ev (i : Fin m) : T (e i)=a i • e i := sym.apply_eigenvectorBasis rfl i
  have unit : ‖v‖=1 := e.orthonormal.norm_eq_one _
  have val : ‖B v‖^2=a j := by
    rw [←real_inner_self_eq_norm_sq,←B.adjoint_inner_left]
    change ⟪T (e j),e j⟫=_
    rw [ev,real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one]; ring
  have lower (w : E) : ‖B v‖*‖w‖≤‖B w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,val,←e.sum_sq_inner_right w,Finset.mul_sum,←real_inner_self_eq_norm_sq,←B.adjoint_inner_left]
    change _≤⟪T w,w⟫
    rw [←e.sum_inner_mul_inner (T w) w]
    apply Finset.sum_le_sum; intro i _
    have hi : ⟪T w,e i⟫=a i*⟪e i,w⟫ := by
      calc ⟪T w,e i⟫=⟪w,T (e i)⟫ := sym _ _
           _=⟪T (e i),w⟫ := real_inner_comm ..
           _=_ := by rw [ev,real_inner_smul_left]
    rw [hi]; nlinarith only [mul_le_mul_of_nonneg_right (last i) (sq_nonneg ⟪e i,w⟫)]
  have least : IsLeast ((fun x : E => ‖B x‖) '' sphere 0 1) ‖B v‖ := by
    refine ⟨⟨v,by simpa using unit,rfl⟩,?_⟩; rintro _ ⟨x,hx,rfl⟩
    simpa [show ‖x‖=1 by simpa using hx] using lower x
  have sg : gain B=‖B v‖ := least.csInf_eq
  refine ⟨v,unit,sg.symm,?_,fun w => sg ▸ lower w⟩
  change T (e j)=_; rw [ev,sg,val]
end Paper.TwoLevel
