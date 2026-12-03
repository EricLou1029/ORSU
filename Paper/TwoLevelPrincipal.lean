import Paper.TwoLevelDecoder
import ScalarPrice.Prices

/-! The principal pair that attains the full-state lower bound. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n m : ℕ}

theorem principal_pair (V : Submodule ℝ (Space n)) (O : Space n →L[ℝ] Space m)
    (rows : ∀ y,O (O.adjoint y)=y) (less : m<n)
    {s : ℝ} (hs : 0<s) (hs1 : s≤1) (v : V) (uv : ‖v‖=1)
    (sv : ‖O v‖=s) (normal : (restricted V O).adjoint (O v)=s^2 • v)
    (floor : ∀ x : V,s*‖x‖≤‖O x‖) :
    ∃ p : Space m, ∃ w : Space n, ‖p‖=1 ∧ ‖w‖=1 ∧ w∈Vᗮ ∧
      O v=s • p ∧ O w=Real.sqrt (1-s^2) • p := by
  let p := s⁻¹ • O (v:Space n)
  let c := Real.sqrt (1-s^2)
  have side : 0≤1-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0≤1+s by linarith)]
  have cs : c^2=1-s^2 := Real.sq_sqrt side
  have pn : ‖p‖=1 := by rw [show p=_ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),sv,inv_mul_cancel₀ hs.ne']
  have vp : O (v:Space n)=s • p := (smul_inv_smul₀ hs.ne' _).symm
  have coord : V.orthogonalProjectionOnto (O.adjoint p)=s • v := by
    change (O.comp V.subtypeL).adjoint (O (v:Space n))=s^2 • v at normal
    rw [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL] at normal
    change V.orthogonalProjectionOnto (O.adjoint (O v))=s^2 • v at normal
    dsimp [p]; rw [map_smul,map_smul,normal,smul_smul,show s⁻¹*s^2=s by field_simp]
  have pq : V.starProjection (O.adjoint p)=s • (v:Space n) := congrArg Subtype.val coord
  by_cases one : s=1
  · obtain ⟨z,zker,nzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f:=O.toLinearMap) (by simpa using less))
    have nz : 0<‖z‖ := norm_pos_iff.mpr nzero
    have oz : O z=0 := zker
    have perp : z∈Vᗮ := by
      apply (V.mem_orthogonal _).mpr; intro x hx
      let u : V := ⟨x,hx⟩
      have normu : ‖O x‖=‖x‖ := by
        apply le_antisymm ((O.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right (row_contraction O rows) (norm_nonneg x)))
        simpa [one,u] using floor u
      have ou : O.adjoint (O x)=x := by
        apply sub_eq_zero.mp; apply norm_eq_zero.mp
        have inn : ⟪O.adjoint (O x),x⟫=⟪O x,O x⟫ := O.adjoint_inner_left ..
        rw [real_inner_self_eq_norm_sq,normu] at inn
        have eq := norm_sub_sq_real (O.adjoint (O x)) x
        rw [row_isometry O rows,normu,inn] at eq
        nlinarith only [eq]
      calc ⟪x,z⟫=⟪O.adjoint (O x),z⟫ := by rw [ou]
           _=0 := by rw [O.adjoint_inner_left,oz,inner_zero_right]
    refine ⟨p,‖z‖⁻¹ • z,pn,?_,Vᗮ.smul_mem _ perp,vp,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz),inv_mul_cancel₀ nz.ne']
    · simp [oz,one]
  · have cp : 0<c := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hs1 one)) (show 0<1+s by linarith)])
    let z := Vᗮ.starProjection (O.adjoint p)
    have zn : ‖z‖=c := by
      have len := V.norm_sq_eq_add_norm_sq_starProjection (O.adjoint p)
      rw [row_isometry O rows,pn,pq,norm_smul,Real.norm_eq_abs,abs_of_pos hs,show ‖(v:Space n)‖=1 from uv,mul_one] at len
      apply (sq_eq_sq₀ (norm_nonneg _) cp.le).mp
      change 1^2=s^2+‖z‖^2 at len; linarith
    have oz : O z=c^2 • p := by
      change O (Vᗮ.starProjection (O.adjoint p))=_
      rw [Submodule.starProjection_orthogonal_val,pq,map_sub,rows p,O.map_smul,vp,cs]; module
    refine ⟨p,c⁻¹ • z,pn,?_,Vᗮ.smul_mem _ (Vᗮ.orthogonalProjectionOnto _).property,vp,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr cp),zn,inv_mul_cancel₀ cp.ne']
    · rw [map_smul,oz,smul_smul,show c⁻¹*c^2=c by field_simp]
end Paper.TwoLevel
