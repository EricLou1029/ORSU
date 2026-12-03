import Paper.TwoLevelPrincipal

set_option autoImplicit false
noncomputable section
namespace FreshEarly
open Paper Paper.TwoLevel ScalarPrice
open scoped RealInnerProductSpace
variable {n m : ℕ}

/-- Reconstruct the intermediate identity (C, TeX 1716–1718) and both exact
norms directly on the row-normalized experiment. Express the inverse of Gram
by its Moore–Penrose inverse and also prove injectivity of Gram. -/
theorem gram_identity (V : Submodule ℝ (Space n)) (O : Space n →L[ℝ] Space m)
    (rows : ∀ y, O (O.adjoint y)=y) (dimV : 0<Module.finrank ℝ V)
    (hs : 0<gain (restricted V O)) (less : m<n) :
    let B := restricted V O
    let D := Ellipsoid.pinv B
    let G := B.adjoint.comp B
    let T := D.comp (O.comp Vᗮ.starProjection)
    Function.Injective G ∧
      T.comp T.adjoint = Ellipsoid.pinv G - ContinuousLinearMap.id ℝ V ∧
      ‖D‖ = (gain B)⁻¹ ∧ ‖T‖ = Real.sqrt (1-(gain B)^2)/(gain B) := by
  intro B D G T
  let s := gain B
  obtain ⟨v,uv,sv,normal,floor⟩ := smallest_singular B dimV
  obtain ⟨left,nd⟩ := ls_identity V O hs floor
  have leftB (x : V) : D (B x) = x := left x
  have injB : Function.Injective B := fun x y eq => by rw [←leftB x,←leftB y,eq]
  have injG : Function.Injective G := (injective_iff_map_eq_zero _).mpr (by
    intro x hx
    apply injB; rw [map_zero]
    apply norm_eq_zero.mp
    have e : ⟪B x,B x⟫=0 := by rw [←B.adjoint_inner_left]; change ⟪G x,x⟫=0; rw [hx,inner_zero_left]
    rw [real_inner_self_eq_norm_sq] at e
    nlinarith)
  have surG : Function.Surjective G := (LinearMap.injective_iff_surjective).mp injG
  have rightG (x : V) : G (Ellipsoid.pinv G x) = x := by
    obtain ⟨u,rfl⟩ := surG x
    exact (Ellipsoid.apply_pinv G _).trans (Submodule.starProjection_eq_self_iff.mpr ⟨u,rfl⟩)
  have adjleft (v : V) : B.adjoint (D.adjoint v)=v := by
    apply ext_inner_right ℝ; intro x
    rw [B.adjoint_inner_left,D.adjoint_inner_left,leftB]
  have dd (v : V) : G (D (D.adjoint v))=v := by
    apply ext_inner_right ℝ; intro w
    change ⟪B.adjoint (B (D (D.adjoint v))),w⟫=_
    rw [B.adjoint_inner_left,show B (D (D.adjoint v))=B.toLinearMap.range.starProjection (D.adjoint v) from Ellipsoid.apply_pinv ..]
    rw [B.toLinearMap.range.inner_starProjection_left_eq_right]
    rw [Submodule.starProjection_eq_self_iff.mpr (show B w∈B.toLinearMap.range from ⟨w,rfl⟩)]
    rw [D.adjoint_inner_left,leftB]
  have idGram : T.comp T.adjoint = Ellipsoid.pinv G - ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext; intro x
    let z := O.adjoint (D.adjoint x)
    have pz : V.starProjection z=(x:Space n) := by
      have q := adjleft x
      change (O.comp V.subtypeL).adjoint (D.adjoint x)=x at q
      rw [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL] at q
      exact congrArg Subtype.val q
    have act : T.adjoint x=Vᗮ.starProjection z := by
      change (D.comp (O.comp Vᗮ.starProjection)).adjoint x=_
      rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
        show Vᗮ.starProjection.adjoint=Vᗮ.starProjection from isSelfAdjoint_starProjection Vᗮ]; rfl
    change D (O (Vᗮ.starProjection (T.adjoint x)))= Ellipsoid.pinv G x-x
    have twice : Vᗮ.starProjection (Vᗮ.starProjection z)=Vᗮ.starProjection z :=
      Submodule.starProjection_eq_self_iff.mpr (Vᗮ.starProjection_apply_mem z)
    rw [act,twice,
      Submodule.starProjection_orthogonal_val,pz,map_sub,show O z=D.adjoint x from rows _,map_sub,left x]
    exact congrArg (fun u => u-x) (injG ((dd x).trans (rightG x).symm))
  have hs1 : s≤1 := (sv ▸ B.le_opNorm v) |>.trans (by
    simpa [uv,B,restricted] using (show ‖restricted V O‖ ≤ 1 from
      (restricted V O).opNorm_le_bound zero_le_one (fun x => by
        calc ‖O (x:Space n)‖ ≤ ‖O‖*‖x‖ := O.le_opNorm x
             _ ≤ 1*‖x‖ := mul_le_mul_of_nonneg_right (row_contraction O rows) (norm_nonneg _))))
  obtain ⟨p,w,up,uw,perp,ov,ow⟩ := principal_pair V O rows less hs hs1 v uv sv normal floor
  have dp : D p = s⁻¹ • v := by
    have eq := left v
    rw [ov,map_smul] at eq
    rw [←eq,inv_smul_smul₀ hs.ne']
  have nD : ‖D‖=s⁻¹ := by
    refine le_antisymm nd ?_
    have e := D.le_opNorm p
    simpa [dp,up,uv,norm_smul,Real.norm_eq_abs, abs_of_pos (show 0<s from hs)] using e
  have nT : ‖T‖=Real.sqrt (1-s^2)/s := by
    refine le_antisymm (tail_amplification V O rows hs hs1 floor) ?_
    have e := T.le_opNorm w
    change ‖D (O (Vᗮ.starProjection w))‖≤‖T‖*‖w‖ at e
    rw [Submodule.starProjection_eq_self_iff.mpr perp,ow,map_smul,dp,smul_smul,norm_smul,uv,uw] at e
    simpa [div_eq_mul_inv,Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (show 0<s from hs)] using e
  exact ⟨injG,idGram,nD,nT⟩
#print axioms gram_identity
end FreshEarly
