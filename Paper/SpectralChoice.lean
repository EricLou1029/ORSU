import Paper.Spectrum
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The ordered-eigenvalue projector criterion underlying target design. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {H : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

/-- An isometric synthesis matrix with exactly the chosen frame vectors as its columns. -/
def frameColumns (hv : Orthonormal ℝ v) (J : Finset (Fin n)) {q : ℕ} (e : J ≃ Fin q) :
    Space q →ₗᵢ[ℝ] Space n := by
  classical
  let S := Submodule.span ℝ ((J.image v : Finset (Space n)) : Set (Space n))
  let b := (OrthonormalBasis.span hv J).reindex e
  exact S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry

theorem frameColumns_basis (hv : Orthonormal ℝ v) (J : Finset (Fin n)) {q : ℕ}
    (e : J ≃ Fin q) (i : Fin q) :
    frameColumns hv J e (EuclideanSpace.basisFun (Fin q) ℝ i) = v (e.symm i) := by
  classical
  change (((OrthonormalBasis.span hv J).reindex e).repr.symm
    (EuclideanSpace.basisFun (Fin q) ℝ i) : Space n) = _
  rw [EuclideanSpace.basisFun_apply,OrthonormalBasis.repr_symm_single,
    OrthonormalBasis.reindex_apply,OrthonormalBasis.span_apply]

theorem frameColumns_adjoint_sq (hv : Orthonormal ℝ v) (J : Finset (Fin n)) {q : ℕ}
    (e : J ≃ Fin q) (x : Space n) :
    ‖(frameColumns hv J e).toContinuousLinearMap.adjoint x‖^2 = ∑ i ∈ J, ⟪v i,x⟫^2 := by
  classical
  let U := (frameColumns hv J e).toContinuousLinearMap
  rw [← (EuclideanSpace.basisFun (Fin q) ℝ).sum_sq_inner_right]
  calc ∑ i : Fin q, ⟪EuclideanSpace.basisFun (Fin q) ℝ i,U.adjoint x⟫^2 =
          ∑ i : Fin q, ⟪v (e.symm i),x⟫^2 := by
            apply Finset.sum_congr rfl
            intro i _
            rw [U.adjoint_inner_right]
            exact congrArg (fun z => ⟪z,x⟫^2) (frameColumns_basis hv J e i)
       _ = ∑ i : J, ⟪v i,x⟫^2 := e.symm.sum_comp (fun j : J => ⟪v j,x⟫^2)
       _ = _ := Finset.sum_coe_sort J (fun i => ⟪v i,x⟫^2)

def leadingColumns (hv : Orthonormal ℝ v) (k : Fin n) : Space (k.val+1) →ₗᵢ[ℝ] Space n :=
  frameColumns hv (Finset.Iic k) ((Finset.Iic k).orderIsoOfFin (Fin.card_Iic k)).toEquiv.symm

theorem leadingColumns_mem (hv : Orthonormal ℝ v) (k : Fin n) (z : Space (k.val+1)) :
    leadingColumns hv k z ∈ leadingSpan v k := by
  classical
  have mem : leadingColumns hv k z ∈ Submodule.span ℝ
      (((Finset.Iic k).image v : Finset (Space n)) : Set (Space n)) := Subtype.property _
  simpa [leadingSpan,Finset.coe_image] using mem

/-- A nonzero column combination perpendicular to any specified `k.val` vectors. -/
theorem common_columns (k : Fin n) (U : Space (k.val+1) →ₗᵢ[ℝ] Space n)
    (w : Fin n → Space n) :
    ∃ z : Space (k.val+1), z ≠ 0 ∧ ∀ j < k, ⟪w j,U z⟫ = 0 := by
  let f : Space (k.val+1) →ₗ[ℝ] (Iio k → ℝ) := LinearMap.pi fun j =>
    (innerSL ℝ (w j.val)).toLinearMap.comp U.toLinearMap
  have hdim : Module.finrank ℝ (Iio k → ℝ) < Module.finrank ℝ (Space (k.val+1)) := by
    rw [finrank_euclideanSpace_fin,Module.finrank_pi,← Nat.card_eq_fintype_card,← Finset.coe_Iio]
    change Nat.card ↥(Finset.Iio k) < _
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Fin.card_Iio]
    exact Nat.lt_succ_self _
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hdim)
  exact ⟨z,hne,fun j hj => congrFun (show f z = 0 from hz) ⟨j,hj⟩⟩

/-- Necessity of the eigenvalue threshold for domination of any rank-k projector. -/
theorem cutoff_of_dominates (hf : OrderedFrame H v a) (k : Fin n)
    (U : Space (k.val+1) →ₗᵢ[ℝ] Space n)
    (dom : (H-U.toContinuousLinearMap.comp U.toContinuousLinearMap.adjoint).IsPositive) :
    1 ≤ a k := by
  obtain ⟨z,hz,horth⟩ := common_columns k U v
  have idu : U.toContinuousLinearMap.adjoint (U z) = z :=
    DFunLike.congr_fun U.adjoint_comp_self z
  have ub : ⟪U z,H (U z)⟫ ≤ a k*‖U z‖^2 := by
    rw [← frame_parseval hf.1,Finset.mul_sum,frame_rayleigh hf]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : k ≤ i
    · exact mul_le_mul_of_nonneg_right (hf.2.1 hi) (sq_nonneg _)
    · simp [horth i (lt_of_not_ge hi)]
  have lb := dom.inner_nonneg_right (U z)
  change 0 ≤ ⟪U z,H (U z)-U (U.toContinuousLinearMap.adjoint (U z))⟫ at lb
  rw [idu,inner_sub_right,real_inner_self_eq_norm_sq] at lb
  have pos : 0 < ‖U z‖^2 := by rw [U.norm_map]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  exact le_of_mul_le_mul_right (a := ‖U z‖^2) (by linarith only [lb,ub] : 1*‖U z‖^2 ≤ _) pos

/-- Every choice of the top eigenframe gives a dominated projector at or above the threshold. -/
theorem dominates_leading (hH : H.IsPositive) (hf : OrderedFrame H v a) (k : Fin n)
    (hk : 1 ≤ a k) :
    let U := (leadingColumns hf.1 k).toContinuousLinearMap
    (H - U.comp U.adjoint).IsPositive := by
  intro U
  refine ⟨hH.isSymmetric.sub U.isPositive_self_comp_adjoint.isSymmetric,fun x => ?_⟩
  change 0 ≤ ⟪H x - U (U.adjoint x),x⟫
  rw [inner_sub_left,show ⟪H x,x⟫ = ⟪x,H x⟫ from real_inner_comm _ _,
    ← U.adjoint_inner_right,real_inner_self_eq_norm_sq]
  apply sub_nonneg.mpr
  change ‖(frameColumns hf.1 (Finset.Iic k) _).toContinuousLinearMap.adjoint x‖^2 ≤ _
  rw [frameColumns_adjoint_sq,frame_rayleigh hf]
  calc _ ≤ ∑ i ∈ Finset.Iic k, a i*⟪v i,x⟫^2 := Finset.sum_le_sum (fun i hi => by
          have hh := hk.trans (hf.2.1 (Finset.mem_Iic.mp hi))
          nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ⟪v i,x⟫)])
       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => mul_nonneg (by simpa [hf.2.2,real_inner_smul_right,real_inner_self_eq_norm_sq,
            hf.1.norm_eq_one] using hH.inner_nonneg_right (v i)) (sq_nonneg _))

theorem id_dominates_columns {q : ℕ} (U : Space q →ₗᵢ[ℝ] Space n) :
    let L := U.toContinuousLinearMap
    (ContinuousLinearMap.id ℝ (Space n) - L.comp L.adjoint).IsPositive := by
  intro L
  refine ⟨(ContinuousLinearMap.isPositive_id (𝕜 := ℝ) (E := Space n)).isSymmetric.sub
    L.isPositive_self_comp_adjoint.isSymmetric,fun x => ?_⟩
  change 0 ≤ ⟪x - L (L.adjoint x),x⟫
  rw [inner_sub_left,← L.adjoint_inner_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  apply sub_nonneg.mpr
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  calc ‖L.adjoint x‖ ≤ ‖L.adjoint‖*‖x‖ := L.adjoint.le_opNorm x
       _ ≤ 1*‖x‖ := by
         rw [ContinuousLinearMap.adjoint.norm_map]
         exact mul_le_mul_of_nonneg_right U.norm_toContinuousLinearMap_le (norm_nonneg _)
       _ = _ := one_mul _

end Paper.Target

