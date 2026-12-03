import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Paper.ExactLiftsStatement

/-! Rectangular trace duality, including all zero singular values and zero dimensions. -/
noncomputable section
namespace Paper.NuclearDual
open ScalarPrice ExactLifts Set Matrix Finset
open scoped RealInnerProductSpace
variable {r s : ℕ}

def nuclear (T : Space r →ₗ[ℝ] Space s) := ∑ i : Fin r, T.singularValues i

def pairing (T Y : Space r →ₗ[ℝ] Space s) := LinearMap.trace ℝ (Space r) (Y.adjoint.comp T)

theorem pairing_basis (T Y : Space r →ₗ[ℝ] Space s) (b : OrthonormalBasis (Fin r) ℝ (Space r)) :
    pairing T Y = ∑ i, ⟪Y (b i),T (b i)⟫ := by
  rw [pairing,LinearMap.trace_eq_sum_inner _ b]
  exact sum_congr rfl (fun i _ => Y.adjoint_inner_right _ _)

/-- The nuclear norm is attained over operator-norm contractions, also for
noninjective and nonsurjective rectangular operators. -/
theorem trace_duality (T : Space r →ₗ[ℝ] Space s) :
    IsGreatest (pairing T '' {Y : Space r →ₗ[ℝ] Space s | ‖Y.toContinuousLinearMap‖≤1}) (nuclear T) := by
  classical
  let dim := finrank_euclideanSpace_fin (𝕜:=ℝ) (n:=r)
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis dim
  let σ := fun i : Fin r => T.singularValues i
  have np (i) : 0≤σ i := T.singularValues_nonneg _
  have gram (j) : T.adjoint (T (b j))=(σ j)^2 • b j := by
    rw [show (σ j)^2=_ from T.sq_singularValues_fin dim j]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis dim j
  have prod (i j : Fin r) : ⟪T (b i),T (b j)⟫=(σ j)^2*(if i=j then 1 else 0) := by
    rw [←T.adjoint_inner_right,gram,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
  have val (i) : ‖T (b i)‖=σ i := by
    apply (sq_eq_sq₀ (norm_nonneg _) (np i)).mp
    rw [←real_inner_self_eq_norm_sq,prod]; simp
  let w := fun i : Fin r => (σ i)⁻¹ • T (b i)
  let Y := b.toBasis.constr ℝ w
  have Yb (i) : Y (b i)=w i := b.toBasis.constr_basis ℝ w i
  have win (i j) (h : i≠j) : ⟪w i,w j⟫=0 := by simp [w,real_inner_smul_left,real_inner_smul_right,prod,h]
  have wle (i) : ‖w i‖≤1 := by
    dsimp only [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (np i)),val]
    by_cases h : σ i=0 <;> simp [h]
  have coll (x : Space r) : ‖Y x‖≤‖x‖ := by
    let c := fun i => b.repr x i
    have rep : Y x=∑ i, c i • w i := by
      calc Y x=Y (∑ i,c i • b i) := congrArg Y (b.sum_repr x).symm
           _ = _ := by simp only [map_sum,map_smul,Yb]
    have inner (i) : ⟪c i • w i,∑ j,c j • w j⟫=c i^2*‖w i‖^2 := by
      rw [inner_sum,Finset.sum_eq_single i,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
      · ring
      · intro j _ ji; rw [real_inner_smul_left,real_inner_smul_right,win i j (Ne.symm ji)]; ring
      · simp
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [rep,←real_inner_self_eq_norm_sq,sum_inner]
    simp_rw [inner]
    calc _ ≤ ∑ i,c i^2 := by
           apply sum_le_sum; intro i _
           exact mul_le_of_le_one_right (sq_nonneg _) (by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (wle i))
         _ = ‖x‖^2 := by dsimp [c]; rw [←EuclideanSpace.real_norm_sq_eq,b.repr.norm_map]
  refine ⟨⟨Y,ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simpa using coll x),?_⟩,?_⟩
  · rw [pairing_basis T Y b]
    apply sum_congr rfl; intro i _
    rw [Yb]
    dsimp only [w]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,val]
    change (σ i)⁻¹*σ i^2=σ i
    by_cases h : σ i=0 <;> simp [h,pow_two]
  · rintro _ ⟨Z,hZ,rfl⟩
    rw [pairing_basis T Z b]
    apply sum_le_sum; intro i _
    have zn := Z.toContinuousLinearMap.le_opNorm (b i)
    rw [b.orthonormal.norm_eq_one,mul_one] at zn
    apply (real_inner_le_norm ..).trans
    change ‖Z (b i)‖*‖T (b i)‖≤σ i
    rw [val]
    exact mul_le_of_le_one_left (np i) (zn.trans hZ)
end Paper.NuclearDual
