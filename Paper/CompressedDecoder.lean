import Paper.Ellipsoid

/-! Singular normal equations for the reduced zero-noise decoder in (10.9). -/
noncomputable section
namespace Paper.Moment
open scoped RealInnerProductSpace
variable {E D F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

theorem psd_root (H : E →L[ℝ] E) (hp : H.IsPositive) :
    ∃ P : E →L[ℝ] E, P.adjoint.comp P = H := by
  classical
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let d := hp.isSymmetric.eigenvalues rfl
  let P := ∑ i, (Real.sqrt (d i)) • InnerProductSpace.rankOne ℝ (b i) (b i)
  have hP : P.IsPositive := ContinuousLinearMap.isPositive_sum _ fun i _ =>
    (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (Real.sqrt_nonneg _)
  have he (i) : P (b i) = Real.sqrt (d i) • b i := by
    simp [P,sum_apply,smul_apply,InnerProductSpace.rankOne_apply,orthonormal_iff_ite.mp b.orthonormal,
      ite_smul,smul_ite]
  refine ⟨P,?_⟩
  rw [show P.adjoint=P from hP.isSelfAdjoint]
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  change P (P (b i)) = H (b i)
  rw [he,map_smul,he,smul_smul,Real.mul_self_sqrt (hp.toLinearMap.nonneg_eigenvalues rfl i)]
  exact (hp.isSymmetric.apply_eigenvectorBasis rfl i).symm

def compression (N : D →L[ℝ] E) (H : E →L[ℝ] E) := N.adjoint.comp (H.comp N)

def compressedCorrection (N : D →L[ℝ] E) (H : E →L[ℝ] E) (T : E →L[ℝ] G) : E →L[ℝ] G :=
  (T.comp N).comp ((Ellipsoid.pinv (compression N H)).comp (N.adjoint.comp H))

def compressedDecoder (N : D →L[ℝ] E) (H : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G) : F →L[ℝ] G :=
  (T-compressedCorrection N H T).comp (Ellipsoid.pinv O)

/-- The displayed singular pseudoinverse correction is exact on kernel coordinates and
has squared norm bounded by the quadratic energy everywhere. -/
theorem correction_spec (N : D →L[ℝ] E) (H : E →L[ℝ] E) (T : E →L[ℝ] G) (hp : H.IsPositive)
    (hdom : ∀ u : D, ‖T (N u)‖^2 ≤ ⟪N u,H (N u)⟫) :
    (∀ u, compressedCorrection N H T (N u) = T (N u)) ∧
    (∀ x, ‖compressedCorrection N H T x‖^2 ≤ ⟪x,H x⟫) := by
  obtain ⟨P,hP⟩ := psd_root H hp
  have en (x : E) : ⟪x,H x⟫ = ‖P x‖^2 := by
    rw [←hP]; change ⟪x,P.adjoint (P x)⟫ = _
    rw [P.adjoint_inner_right,real_inner_self_eq_norm_sq]
  let A := compression N H
  have hA : A.IsPositive := hp.adjoint_conj N
  have af (u : D) (x : E) : ⟪u,N.adjoint (H x)⟫ = ⟪P (N u),P x⟫ := by
    rw [N.adjoint_inner_right,←hP]; exact P.adjoint_inner_right ..
  have kernel (u : D) (hu : A u = 0) : P (N u) = 0 := by
    have zz : ⟪P (N u),P (N u)⟫ = 0 :=
      (af u (N u)).symm.trans (show ⟪u,A u⟫ = 0 by rw [hu,inner_zero_right])
    simpa using zz
  let k := fun x => Ellipsoid.pinv A (N.adjoint (H x))
  have normal (x : E) : A (k x) = N.adjoint (H x) := by
    rw [show A (k x)=A (Ellipsoid.pinv A (N.adjoint (H x))) from rfl,Ellipsoid.apply_pinv]
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [←A.toLinearMap.range.orthogonal_orthogonal,hA.isSymmetric.orthogonal_range]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro u hu
    rw [real_inner_comm,af,kernel u hu,inner_zero_left]
  have orth (x : E) (v : D) : ⟪P (N v),P (N (k x))⟫ = ⟪P (N v),P x⟫ :=
    (af v _).symm.trans ((congrArg (fun a : D => ⟪v,a⟫) (normal x)).trans (af v _))
  constructor
  · intro u
    change T (N (k (N u))) = T (N u)
    have h : P (N (k (N u)-u))=0 := kernel _ (by rw [map_sub,normal]; exact sub_self (A u))
    have d := hdom (k (N u)-u)
    rw [en,h,norm_zero,zero_pow (by decide)] at d
    have z : T (N (k (N u)-u)) = 0 := norm_eq_zero.mp (by nlinarith only [d])
    simpa only [map_sub,sub_eq_zero] using z
  · intro x
    change ‖T (N (k x))‖^2 ≤ _
    apply (hdom _).trans
    rw [en,en]
    have d := sq_nonneg ‖P x-P (N (k x))‖
    rw [norm_sub_sq_real,real_inner_comm (P (N (k x))) (P x),←orth x (k x),
      real_inner_self_eq_norm_sq] at d
    linarith

theorem zero_decoder_energy (N : D →L[ℝ] E) (H : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hp : H.IsPositive) (hr : N.toLinearMap.range=O.toLinearMap.ker)
    (hdom : ∀ u : D, ‖T (N u)‖^2 ≤ ⟪N u,H (N u)⟫) (x : E) :
    ‖T x-compressedDecoder N H O T (O x)‖^2 ≤ ⟪x,H x⟫ := by
  obtain ⟨hk,he⟩ := correction_spec N H T hp hdom
  have mem : x - Ellipsoid.pinv O (O x) ∈ N.toLinearMap.range := by
    rw [hr,Ellipsoid.residual_eq_kernel_projection]
    exact O.toLinearMap.ker.starProjection_apply_mem _
  obtain ⟨u,hu⟩ := mem
  have eq := hk u
  change N u = x-Ellipsoid.pinv O (O x) at hu
  rw [hu,map_sub,map_sub] at eq
  have hh : T x - compressedDecoder N H O T (O x) = compressedCorrection N H T x := by
    change T x-(T (Ellipsoid.pinv O (O x))-compressedCorrection N H T (Ellipsoid.pinv O (O x))) = _
    rw [show T x-(T (Ellipsoid.pinv O (O x))-compressedCorrection N H T (Ellipsoid.pinv O (O x))) =
        (T x-T (Ellipsoid.pinv O (O x)))+compressedCorrection N H T (Ellipsoid.pinv O (O x)) by abel,
      ←eq,sub_add_cancel]
  rw [hh]
  exact he x
end Paper.Moment
