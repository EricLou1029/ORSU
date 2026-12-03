import Paper.TargetSelectionZero

/-! Kernels, attainable target ranges, and the exact dimension at zero noise in §3. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n m p : ℕ}

theorem ellipsoid_exact_iff (W : Endom n) (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p)
    (hW : W.IsPositive) (hp : ∀ x : Space n, x≠0 → 0<⟪x,W x⟫) {R : ℝ} (hr : 0<R) :
    VectorRisk.risk {x : Space n | ⟪x,W x⟫≤R^2} O T 0=0 ↔ O.ker≤T.ker := by
  let S := Ellipsoid.positiveRoot W hW hp
  let J := S.symm.toContinuousLinearMap
  let B := O.comp J
  let N := ContinuousLinearMap.id ℝ _ - (Ellipsoid.pinv B).comp B
  let C := (T.comp J).comp N
  have eq : VectorRisk.risk {x : Space n | ⟪x,W x⟫≤R^2} O T 0=R*‖C‖ :=
    (Ellipsoid.zero_noise_decoder W O T hW hp hr).1
  rw [eq,mul_eq_zero,or_iff_right hr.ne',norm_eq_zero]
  constructor
  · intro h x hx
    change O x=0 at hx
    have eig : N (S x)=S x := by
      change S x - Ellipsoid.pinv B (O (S.symm (S x)))=S x
      simp [hx]
    have e := DFunLike.congr_fun h (S x)
    change T (S.symm (N (S x)))=0 at e
    simpa [eig] using e
  · intro h
    apply ContinuousLinearMap.ext
    intro y
    change T (J (N y))=0
    apply h
    change B (N y)=0
    have e : N y=B.toLinearMap.ker.starProjection y := Ellipsoid.residual_eq_kernel_projection B y
    rw [e]
    exact B.toLinearMap.ker.starProjection_apply_mem y

theorem exact_target_range (W : Endom n) (O : Space n →L[ℝ] Space m) (U : Space p →ₗᵢ[ℝ] Space n)
    (hW : W.IsPositive) (hp : ∀ x : Space n, x≠0 → 0<⟪x,W x⟫) {R : ℝ} (hr : 0<R) :
    VectorRisk.risk {x : Space n | ⟪x,W x⟫≤R^2} O U.toContinuousLinearMap.adjoint 0=0 ↔
    U.toLinearMap.range≤O.adjoint.range := by
  rw [ellipsoid_exact_iff W O _ hW hp hr]
  have r : U.toLinearMap.rangeᗮ=U.toContinuousLinearMap.adjoint.ker := U.toContinuousLinearMap.orthogonal_range
  have o : O.toLinearMap.kerᗮ=O.adjoint.range := O.toLinearMap.orthogonal_ker
  rw [←r,←o]
  exact Submodule.le_orthogonal_iff_le_orthogonal

theorem exact_target_dimension (W : Endom n) (O : Space n →L[ℝ] Space m)
    (hW : W.IsPositive) (hp : ∀ x : Space n, x≠0 → 0<⟪x,W x⟫) {R : ℝ} (hr : 0<R) :
    IsGreatest {d : ℕ | ∃ U : Space d →ₗᵢ[ℝ] Space n,
      VectorRisk.risk {x : Space n | ⟪x,W x⟫≤R^2} O U.toContinuousLinearMap.adjoint 0=0}
      (Module.finrank ℝ O.range) := by
  let V := O.adjoint.range
  have dim : Module.finrank ℝ V=Module.finrank ℝ O.range := O.toLinearMap.finrank_range_adjoint
  constructor
  · rw [←dim]
    let b := (stdOrthonormalBasis ℝ V).repr.symm
    let U := V.subtypeₗᵢ.comp b.toLinearIsometry
    exact ⟨U,(exact_target_range W O U hW hp hr).mpr (fun _ ⟨x,h⟩ => h ▸ (b x).property)⟩
  · rintro d ⟨U,hU⟩
    have b := Submodule.finrank_mono ((exact_target_range W O U hW hp hr).mp hU)
    rw [LinearMap.finrank_range_of_inj U.injective,finrank_euclideanSpace_fin] at b
    exact b.trans_eq dim
end Paper.Target
