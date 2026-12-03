import Paper.TargetSelection

/-! Choice of the optimal noiseless target subspace, Theorem 3.5. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def AscendingFrame (H : Endom n) (v : Fin n → Space n) (a : Fin n → ℝ) : Prop :=
  Orthonormal ℝ v ∧ Monotone a ∧ ∀ i, H (v i) = a i • v i

theorem ascending_frame (H : Endom n) (hH : H.IsSymmetric) :
    AscendingFrame H (fun i => hH.eigenvectorBasis finrank_euclideanSpace_fin i.rev)
      (fun i => eigenvalue H hH i.rev) := by
  have hf := canonical_frame H hH
  exact ⟨hf.1.comp Fin.rev Fin.rev_injective,fun _ _ hij => hf.2.1 (Fin.rev_le_rev.mpr hij),
    fun i => hf.2.2 i.rev⟩

private theorem ascending_rayleigh {H : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
    (hf : AscendingFrame H v a) (x : Space n) : ⟪x,H x⟫ = ∑ i, a i*⟪v i,x⟫^2 := by
  have rep : ∑ i, ⟪v i,x⟫ • v i = x := by simpa using (frameBasis hf.1).sum_repr' x
  nth_rw 2 [← rep]
  simp only [map_sum,map_smul,hf.2.2,inner_sum,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x (v i)]
  ring

/-- Min–max norm of the compression of a Gram operator to a q-dimensional
target. An arbitrary orthonormal system spanning the q lowest eigenvectors is optimal. -/
theorem min_gram_norm (Z : Endom n) {v : Fin n → Space n} {a : Fin n → ℝ}
    (hf : AscendingFrame (Z.comp Z.adjoint) v a) (k : Fin n) :
    let f := fun U : Space (k.val+1) →ₗᵢ[ℝ] Space n => ‖U.toContinuousLinearMap.adjoint.comp Z‖^2
    f (leadingColumns hf.1 k) = a k ∧ IsLeast (Set.range f) (a k) := by
  intro f
  let gram := Z.comp Z.adjoint
  have ray (z : Space n) : ⟪z,gram z⟫ = ‖Z.adjoint z‖^2 := by
    change ⟪z,Z (Z.adjoint z)⟫ = _
    rw [← Z.adjoint_inner_left,real_inner_self_eq_norm_sq]
  have hank : 0 ≤ a k := by
    simpa [hf.2.2,real_inner_smul_right,real_inner_self_eq_norm_sq,hf.1.norm_eq_one]
      using Z.isPositive_self_comp_adjoint.inner_nonneg_right (v k)
  have flip (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) :
      ‖U.toContinuousLinearMap.adjoint.comp Z‖ = ‖Z.adjoint.comp U.toContinuousLinearMap‖ := by
    have hh := (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (U.toContinuousLinearMap.adjoint.comp Z)
    simpa using hh.symm
  have lower (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) : a k ≤ f U := by
    obtain ⟨z,hz,ho⟩ := common_columns k U v
    have lower' : a k*‖U z‖^2 ≤ ⟪U z,gram (U z)⟫ := by
      rw [← frame_parseval hf.1,Finset.mul_sum,ascending_rayleigh hf]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : k ≤ i
      · exact mul_le_mul_of_nonneg_right (hf.2.1 hi) (sq_nonneg _)
      · simp [ho i (lt_of_not_ge hi)]
    rw [ray,U.norm_map] at lower'
    have bound := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg z))).mpr
      ((Z.adjoint.comp U.toContinuousLinearMap).le_opNorm z)
    rw [mul_pow,← flip U] at bound
    exact le_of_mul_le_mul_right (a := ‖z‖^2) (lower'.trans bound) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  let U := leadingColumns hf.1 k
  have upper : ‖Z.adjoint.comp U.toContinuousLinearMap‖ ≤ Real.sqrt (a k) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))).mp
    change ‖Z.adjoint (U z)‖^2 ≤ _
    rw [← ray,mul_pow,Real.sq_sqrt hank,← U.norm_map z,← frame_parseval hf.1,Finset.mul_sum,ascending_rayleigh hf]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hf.2.1 hi) (sq_nonneg _)
    · have zero : ⟪v i,U z⟫ = 0 :=
        (mem_leadingSpan_iff hf.1 k _).mp (leadingColumns_mem hf.1 k z) i (lt_of_not_ge hi)
      simp [zero]
  have ub : f U ≤ a k := by
    change ‖U.toContinuousLinearMap.adjoint.comp Z‖^2 ≤ _
    rw [flip U,← Real.sq_sqrt hank]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr upper
  have eq := le_antisymm ub (lower U)
  exact ⟨eq,⟨⟨U,eq⟩,fun _ ⟨u,h⟩ => h ▸ lower u⟩⟩

def whitenedKernel (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (hpos : ∀ x : Space n, x ≠ 0 → 0 < ⟪x,W x⟫) : Endom n :=
  let J := (Ellipsoid.positiveRoot W hW hpos).symm.toContinuousLinearMap
  let B := O.comp J
  ContinuousLinearMap.id ℝ _ - (Ellipsoid.pinv B).comp B

def noiselessCovariance (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (hpos : ∀ x : Space n, x ≠ 0 → 0 < ⟪x,W x⟫) : Endom n :=
  let J := (Ellipsoid.positiveRoot W hW hpos).symm.toContinuousLinearMap
  J.comp ((whitenedKernel W O hW hpos).comp J)

omit [FiniteDimensional ℝ F] in
theorem noiselessCovariance_gram (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (hpos : ∀ x : Space n, x ≠ 0 → 0 < ⟪x,W x⟫) :
    let J := (Ellipsoid.positiveRoot W hW hpos).symm.toContinuousLinearMap
    let Z := J.comp (whitenedKernel W O hW hpos)
    Z.comp Z.adjoint = noiselessCovariance W O hW hpos := by
  intro J Z
  let S := Ellipsoid.positiveRoot W hW hpos
  let N := whitenedKernel W O hW hpos
  let P := (O.comp J).toLinearMap.ker
  have hn (x : Space n) : N x = P.starProjection x := Ellipsoid.residual_eq_kernel_projection _ _
  have hn2 (x : Space n) : N (N x) = N x := by
    rw [hn (N x),hn x]
    exact Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)
  have hs := (Ellipsoid.positiveRoot_spec W hW hpos).1
  have jSym : J.IsSymmetric := by
    intro x y
    have eq := hs.isSymmetric (S.symm x) (S.symm y)
    change ⟪S (S.symm x),S.symm y⟫ = ⟪S.symm x,S (S.symm y)⟫ at eq
    change ⟪S.symm x,y⟫ = ⟪x,S.symm y⟫
    simpa using eq.symm
  have nSym : N.IsSymmetric := by
    intro x y
    change ⟪N x,y⟫ = ⟪x,N y⟫
    rw [hn,hn]
    exact P.starProjection_isSymmetric _ _
  have jAdj : J.adjoint = J := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jSym
  have nAdj : N.adjoint = N := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr nSym
  change (J.comp N).comp (J.comp N).adjoint = J.comp (N.comp J)
  rw [ContinuousLinearMap.adjoint_comp,jAdj,nAdj]
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg J (hn2 (J x))

variable [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] in
/-- Noiseless selection, with the exact matrix W⁻¹ᐟ² N_O W⁻¹ᐟ² of Theorem 3.5. -/
theorem selection_noiseless (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (hpos : ∀ x : Space n, x ≠ 0 → 0 < ⟪x,W x⟫) {R : ℝ} (hR : 0 < R)
    (k : Fin n) {v : Fin n → Space n} {a : Fin n → ℝ}
    (hf : AscendingFrame (noiselessCovariance W O hW hpos) v a) :
    let K := {z : Space n | ⟪z,W z⟫ ≤ R^2}
    let f := fun U : Space (k.val+1) →ₗᵢ[ℝ] Space n => VectorRisk.risk K O U.toContinuousLinearMap.adjoint 0 ^ 2
    f (leadingColumns hf.1 k) = R^2*a k ∧ IsLeast (Set.range f) (R^2*a k) := by
  intro K f
  let J := (Ellipsoid.positiveRoot W hW hpos).symm.toContinuousLinearMap
  let Z := J.comp (whitenedKernel W O hW hpos)
  have eq : Z.comp Z.adjoint = noiselessCovariance W O hW hpos := noiselessCovariance_gram W O hW hpos
  have fg : AscendingFrame (Z.comp Z.adjoint) v a := eq ▸ hf
  obtain ⟨hstar,hall⟩ := min_gram_norm Z fg k
  have form (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) : f U = R^2*‖U.toContinuousLinearMap.adjoint.comp Z‖^2 := by
    have h := (Ellipsoid.zero_noise_decoder W O U.toContinuousLinearMap.adjoint hW hpos hR).1
    change (VectorRisk.risk K O _ _)^2 = _
    rw [h,mul_pow]
    rfl
  have opt : f (leadingColumns hf.1 k) = R^2*a k :=
    (form _).trans (congrArg (fun t : ℝ => R^2*t) hstar)
  exact ⟨opt,⟨⟨_,opt⟩,fun _ ⟨U,hu⟩ => hu ▸ (form U) ▸
    mul_le_mul_of_nonneg_left (hall.2 ⟨U,rfl⟩) (sq_nonneg R)⟩⟩
end Paper.Target

