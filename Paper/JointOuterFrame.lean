import Paper.Plateau

/-! Sections 6–7. Aligned nominal and perturbed eigenframes, including
the exact zero-uncertainty and empty-deep-tail state classes. -/
noncomputable section
namespace Paper.JointOuter
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A C : Endom n} {v w : Fin n → Space n} {a c : Fin n → ℝ}
variable {k : Fin n} {δ M : ℝ}

/-- A unitary alignment of full eigenframes has commutator cost at most
twice the underlying covariance perturbation, with no gap hypothesis. -/
theorem frame_alignment (hA : A.IsPositive) (hC : C.IsPositive)
    (hf : OrderedFrame A v a) (hw : OrderedFrame C w c) (hc : ‖C-A‖≤δ) :
    ∃ S : Space n ≃ₗᵢ[ℝ] Space n, (∀ i, S (v i)=w i) ∧
      ‖S.toContinuousLinearEquiv.toContinuousLinearMap.comp A -
        A.comp S.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 2*δ := by
  let S := (frameBasis hf.1).equiv (frameBasis hw.1) (Equiv.refl _)
  have align (i) : S (v i) = w i := by
    simpa [S] using (frameBasis hf.1).equiv_apply_basis (frameBasis hw.1) (Equiv.refl _) i
  have coeff (i) (x) : ⟪w i,S x⟫ = ⟪v i,x⟫ := by rw [←align,S.inner_map_map]
  have hd := (norm_nonneg _).trans hc
  have cost (x) : ‖S (A x)-C (S x)‖ ≤ δ*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
    rw [←frame_parseval hw.1,mul_pow,←frame_parseval hf.1 x,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [inner_sub_right,coeff,←hA.inner_left_eq_inner_right,hf.2.2,real_inner_smul_left,
      ←hC.inner_left_eq_inner_right,hw.2.2,real_inner_smul_left,coeff,←sub_mul,mul_pow]
    have h := orderedFrame_weyl hf hw i
    rw [norm_sub_rev A C] at h
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) (h.trans hc) 2) (sq_nonneg _)
  refine ⟨S,align,ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun x => ?_)⟩
  change ‖S (A x)-A (S x)‖≤_
  have h' := ((C-A).le_opNorm (S x)).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [S.norm_map] at h'
  calc _ ≤ ‖S (A x)-C (S x)‖+‖C (S x)-A (S x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := by change ‖C (S x)-A (S x)‖≤_ at h'; linarith [cost x]

/-- Every original state factors through a unitary map of the required
commutator cost applied to an actual nominal leading-space vector. -/
theorem covariance_frame_factors (hA : A.IsPositive) (hf : OrderedFrame A v a)
    {x : Space n} (hx : x∈covarianceClass A k δ M) :
    ∃ (S : Space n ≃ₗᵢ[ℝ] Space n) (d : Space n),
      d ∈ leadingSpan v k ∧ ‖d‖≤M ∧ S d=x ∧
      ‖S.toContinuousLinearEquiv.toContinuousLinearMap.comp A -
        A.comp S.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 2*δ := by
  obtain ⟨hm,C,hC,hd,w,c,hw,ho⟩ := hx
  obtain ⟨S,align,cost⟩ := frame_alignment hA hC hf hw hd
  refine ⟨S,S.symm x,(mem_leadingSpan_iff hf.1 k _).mpr (fun i hi => ?_),by simpa using hm,
    S.apply_symm_apply x,cost⟩
  rw [←S.inner_map_map (v i) (S.symm x),align,S.apply_symm_apply]; exact ho i hi

/-- Exact state class at δ = 0, including a tie across the cutoff. -/
theorem covariance_zero_radius (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n) (M : ℝ) :
    covarianceClass A k 0 M = {x : Space n | ‖x‖≤M ∧ ∀ i, a i<a k → ⟪v i,x⟫=0} := by
  ext x
  constructor
  · rintro ⟨hm,C,_,hd,w,b,hw,hz⟩
    have eq : C=A := sub_eq_zero.mp (norm_eq_zero.mp (hd.antisymm (norm_nonneg _)))
    subst C
    exact ⟨hm,(union_leading_spaces_eq hA hf k x).mp ⟨w,b,hw,(mem_leadingSpan_iff hw.1 k x).mpr hz⟩⟩
  · rintro ⟨hn,ht⟩
    obtain ⟨w,b,hw,hm⟩ := (union_leading_spaces_eq hA hf k x).mpr ht
    exact ⟨hn,A,hA,by simp,w,b,hw,(mem_leadingSpan_iff hw.1 k x).mp hm⟩

/-- When no nominal eigenvalue lies in the deep tail, every state in the
full closed amplitude ball is feasible. -/
theorem covariance_no_deep_tail (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (hd : 0≤δ) (hno : ∀ i, a k-2*δ ≤ a i) (M : ℝ) :
    covarianceClass A k δ M = Metric.closedBall 0 M := by
  ext x
  constructor
  · exact fun h => by simpa using h.1
  · intro hx
    apply plateau_ball_subset hA hf k hd (by simpa using hx)
    rw [←(frameBasis hf.1).sum_repr' x]
    apply Submodule.sum_mem; intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i,hno i,by simp⟩

end Paper.JointOuter
