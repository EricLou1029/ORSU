import Paper.JointOuterEndpoints
import Paper.JointOuterFrame
import Paper.CovarianceGraph

/-! The operator-factor outer body of Appendix F in actual spectral coordinates. -/
noncomputable section
namespace Paper.JointOuter
open PaperGeometry Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Simultaneous operator budgets and amplitude in a spectral splitting. -/
def opBody (e : Space n ≃ₗᵢ[ℝ] HilbertPair E F) (H : E →L[ℝ] E) (L : F →L[ℝ] F)
    (δ M : ℝ) : Set (Space n) :=
  {x | ‖x‖≤M ∧ ∃ (X : E →L[ℝ] F) (d : E), ‖X‖≤1 ∧ ‖X.comp H-L.comp X‖≤2*δ ∧
    ‖d‖≤M ∧ X d=(e x).snd}

private def inc : E →L[ℝ] HilbertPair E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem inc_norm (x : E) : ‖(inc x : HilbertPair E F)‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖x‖^2+‖(0:F)‖^2=‖x‖^2; simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The two simultaneous budgets hold for each original covariance state. -/
theorem covariance_subset_opBody (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (e : Space n ≃ₗᵢ[ℝ] HilbertPair E F) (H : E →L[ℝ] E) (L : F →L[ℝ] F)
    (hdiag : ∀ y, e (A y)=blockDiagonal H L (e y))
    (hfirst : ∀ i≤k, (e (v i)).snd=0) {δ M : ℝ} :
    covarianceClass A k δ M ⊆ opBody e H L δ M := by
  intro x hx
  obtain ⟨S,d,hd,hm,he,hcost⟩ := covariance_frame_factors hA hf hx
  let R := S.toContinuousLinearEquiv.toContinuousLinearMap
  let T := (WithLp.sndL 2 ℝ E F).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let I := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (inc (E:=E) (F:=F))
  let X := T.comp (R.comp I)
  have I_norm (y) : ‖I y‖=‖y‖ := (e.symm.norm_map _).trans (inc_norm _)
  have T_bound (y) : ‖T y‖≤‖y‖ := (WithLp.norm_snd_le E (e y)).trans_eq (e.norm_map y)
  have ih (y : E) : I (H y)=A (I y) := by
    apply e.injective
    rw [hdiag]
    simp only [I,ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe,e.apply_symm_apply]
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · rfl
    · change 0=L 0; simp
  have tl (y) : L (T y)=T (A y) := by
    change L (e y).snd=(e (A y)).snd
    rw [hdiag]; rfl
  have ker : leadingSpan v k ≤ LinearMap.ker T.toLinearMap := by
    apply Submodule.span_le.mpr; rintro _ ⟨i,hi,rfl⟩; exact hfirst _ hi
  have dz : (e d).snd=0 := ker hd
  have di : I (e d).fst = d := by
    apply e.injective
    change e (e.symm (inc (e d).fst))=e d
    rw [e.apply_symm_apply]
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · rfl
    · exact dz.symm
  refine ⟨hx.1,X,(e d).fst,?_,?_,(WithLp.norm_fst_le E (e d)).trans ((e.norm_map _).le.trans hm),?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro y
    simpa [X,R,I_norm] using T_bound (R (I y))
  · apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hcost); intro y
    change ‖T (R (I (H y)))-L (T (R (I y)))‖≤_
    rw [ih,tl,←map_sub]
    calc _ ≤ ‖(R.comp A-A.comp R) (I y)‖ := T_bound _
         _ ≤ ‖R.comp A-A.comp R‖*‖I y‖ := (R.comp A-A.comp R).le_opNorm _
         _ ≤ _ := by rw [I_norm]; exact mul_le_mul_of_nonneg_right hcost (norm_nonneg _)
  · change (e (S (I (e d).fst))).snd=_
    rw [di,he]

/-- In spectral head/tail coordinates the factor body is realized by the
half-difference of two states of the original covariance class. -/
theorem opBody_third_mem_halfDiff (hA : A.IsPositive) (k : Fin n)
    (e : Space n ≃ₗᵢ[ℝ] HilbertPair E F) (H : E →L[ℝ] E) (L : F →L[ℝ] F)
    (hdiag : ∀ y, e (A y)=blockDiagonal H L (e y))
    (hhead : ∀ d : E, ∃ w c, OrderedFrame A w c ∧ e.symm (WithLp.toLp 2 (d,(0:F)))∈leadingSpan w k)
    {δ M : ℝ} {x : Space n} (hx : x∈opBody e H L δ M) :
    (3:ℝ)⁻¹ • x ∈ halfDiff (covarianceClass A k δ M) := by
  obtain ⟨hn,X,d,hX,hres,hd,hz⟩ := hx
  let K := covarianceClass A k δ M
  have hM := (norm_nonneg _).trans hn
  have hpz : ‖(e x).fst‖^2+‖(e x).snd‖^2≤M^2 := by
    rw [←WithLp.prod_norm_sq_eq_of_L2,e.norm_map]; exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  have graph (u : E) (t : ℝ) (ht : |t|=1/2)
      (norm : ‖(WithLp.toLp 2 (u,t • X u) : HilbertPair E F)‖≤M) :
      WithLp.toLp 2 (u,t • X u) ∈ e.symm ⁻¹' K := by
    apply covariance_graph_ball hA k e H L hdiag hhead (t • X) _ u norm
    have eq : (t • X).comp H - L.comp (t • X) = t • (X.comp H-L.comp X) := by ext q; simp [smul_sub]
    rw [eq,norm_smul,Real.norm_eq_abs,ht]; linarith
  obtain ⟨b,hb,c,hc,hbc⟩ := joint_graph_half hX hM hpz hd hz graph
  refine ⟨e.symm b,hb,e.symm c,hc,?_⟩
  change (3:ℝ)⁻¹ • e x = _ at hbc
  have h := congrArg e.symm hbc
  simpa only [map_smul,map_sub,e.symm_apply_apply] using h

end Paper.JointOuter
