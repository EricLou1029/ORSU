import Paper.TwoLevelSingular
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Least-squares reconstruction and the exact tail amplification bound. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def restricted (V : Submodule ℝ E) (O : E →L[ℝ] F) := O.comp V.subtypeL
def lsDecoder (V : Submodule ℝ E) (O : E →L[ℝ] F) := V.subtypeL.comp (Ellipsoid.pinv (restricted V O))

theorem row_isometry (O : E →L[ℝ] F) (rows : ∀ y,O (O.adjoint y)=y) (y : F) : ‖O.adjoint y‖=‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,O.adjoint_inner_left,rows]

theorem row_contraction (O : E →L[ℝ] F) (rows : ∀ y,O (O.adjoint y)=y) : ‖O‖≤1 := by
  rw [←ContinuousLinearMap.adjoint.norm_map O]
  exact O.adjoint.opNorm_le_bound zero_le_one (fun y => by simp [row_isometry O rows y])

omit [FiniteDimensional ℝ F] in
theorem ls_identity (V : Submodule ℝ E) (O : E →L[ℝ] F) {s : ℝ} (hs : 0<s)
    (floor : ∀ v : V,s*‖v‖≤‖restricted V O v‖) :
    (∀ v : V,Ellipsoid.pinv (restricted V O) (O v)=v) ∧
      ‖Ellipsoid.pinv (restricted V O)‖≤s⁻¹ := by
  let B := restricted V O
  let D := Ellipsoid.pinv B
  have inj : Function.Injective B := (injective_iff_map_eq_zero _).mpr (fun v h => by
    have le := floor v
    change s*‖v‖≤‖B v‖ at le; rw [h,norm_zero] at le
    by_contra nv; exact (not_le.mpr (mul_pos hs (norm_pos_iff.mpr nv))) le)
  constructor
  · intro v; apply inj
    exact (Ellipsoid.apply_pinv B _).trans (Submodule.starProjection_eq_self_iff.mpr ⟨v,rfl⟩)
  · apply D.opNorm_le_bound (inv_nonneg.mpr hs.le)
    intro y
    have le := floor (D y)
    change s*‖D y‖≤‖B (D y)‖ at le
    rw [show B (D y)=B.toLinearMap.range.starProjection y from Ellipsoid.apply_pinv B y] at le
    rw [←div_eq_inv_mul,le_div_iff₀ hs,mul_comm]
    exact le.trans (B.toLinearMap.range.norm_starProjection_apply_le y)

theorem tail_amplification (V : Submodule ℝ E) (O : E →L[ℝ] F) (rows : ∀ y,O (O.adjoint y)=y)
    {s : ℝ} (hs : 0<s) (hs1 : s≤1) (floor : ∀ v : V,s*‖v‖≤‖restricted V O v‖) :
    ‖(Ellipsoid.pinv (restricted V O)).comp (O.comp Vᗮ.starProjection)‖≤Real.sqrt (1-s^2)/s := by
  let B := restricted V O
  let D := Ellipsoid.pinv B
  let T := D.comp (O.comp Vᗮ.starProjection)
  obtain ⟨left,nd⟩ := ls_identity V O hs floor
  have side : 0≤1-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0≤1+s by linarith)]
  rw [←ContinuousLinearMap.adjoint.norm_map T]
  apply T.adjoint.opNorm_le_bound (by positivity)
  intro w
  let z := O.adjoint (D.adjoint w)
  have py : V.orthogonalProjectionOnto z=w := by
    apply ext_inner_right ℝ; intro v
    rw [V.inner_orthogonalProjectionOnto_eq_of_mem_right]
    change ⟪O.adjoint (D.adjoint w),(v:E)⟫=_
    rw [O.adjoint_inner_left,D.adjoint_inner_left,left]
  have act : T.adjoint w=Vᗮ.starProjection z := by
    change (D.comp (O.comp Vᗮ.starProjection)).adjoint w=_
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
      show Vᗮ.starProjection.adjoint=Vᗮ.starProjection from isSelfAdjoint_starProjection Vᗮ]; rfl
  have length := V.norm_sq_eq_add_norm_sq_starProjection z
  have pz : V.starProjection z=(w:E) := congrArg Subtype.val py
  rw [pz] at length
  have cap := D.adjoint.le_opNorm w
  rw [ContinuousLinearMap.adjoint.norm_map] at cap
  have bound : ‖z‖≤s⁻¹*‖w‖ := (row_isometry O rows _).le.trans
    (cap.trans (mul_le_mul_of_nonneg_right nd (norm_nonneg _)))
  rw [act]; apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,Real.sq_sqrt side,div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
  have q := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [mul_pow,inv_pow,←div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hs)] at q
  change ‖z‖^2=‖w‖^2+‖Vᗮ.starProjection z‖^2 at length
  nlinarith only [q,congrArg (fun a => a*s^2) length]
end Paper.TwoLevel
