import Paper.GapSharpness
import Paper.Extension
import Paper.FiberRisk

/-! The inner inclusion of Theorem 3.1 and exact identification. -/
noncomputable section
namespace Paper
open Set ScalarPrice
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

/-- The ellipsoid of §3 in the nominal eigenframe, written as its quadratic
inequality. The paper takes B = 1 + β(d_*). -/
def recoveryEllipsoid (D : Endom n) (B δ M : ℝ) : Set (Space n) :=
  {x | ‖x‖^2 + ‖D x‖^2 / (Real.sqrt 3 * B * δ^2) ≤ M^2*(1+B/Real.sqrt 3)}

theorem recoveryEllipsoid_inner (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M B : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hB : 0 < B)
    {x : Space n} (hx : x ∈ recoveryEllipsoid (spectralDeficit v a k) B δ M) :
    (2+2*B/Real.sqrt 3)⁻¹ • x ∈ halfDiff (covarianceClass A k δ M) := by
  let D := spectralDeficit v a k
  let t := B/Real.sqrt 3
  let q := ‖D x‖/(Real.sqrt 3*δ)
  let c := 2+2*B/Real.sqrt 3
  have hs : 0 < Real.sqrt 3 := by positivity
  have ht : 0 < t := div_pos hB hs
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : q^2 / t = ‖D x‖^2 / (Real.sqrt 3 * B * δ^2) := by
    dsimp [q,t]
    field_simp
  have he : ‖x‖^2 + q^2/t ≤ M^2*(1+t) := by rw [hq]; exact hx
  have hcauchy : (‖x‖+q)^2 ≤ (1+t)*(‖x‖^2+q^2/t) := by
    have eq : t*(q^2/t)=q^2 := by field_simp
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith [sq_nonneg (t*‖x‖-q),congrArg (fun s => t*s) eq]
  have hcost : ‖x‖+q ≤ M*(1+t) := by
    apply le_of_sq_le_sq _ (mul_nonneg hM (by positivity))
    nlinarith only [hcauchy,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+t)]
  apply realizable_differences hA hf k hδ
  change 2*‖c⁻¹ • x‖ + 2/(Real.sqrt 3*δ)*‖D (c⁻¹ • x)‖ ≤ M
  rw [map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
  have eq : 2*(c⁻¹*‖x‖) + 2/(Real.sqrt 3*δ)*(c⁻¹*‖D x‖) = 2*(‖x‖+q)/c := by
    dsimp [q]; ring
  rw [eq,div_le_iff₀ hc]
  change 2*(‖x‖+q) ≤ M*(2+2*B/Real.sqrt 3)
  dsimp [t] at hcost
  calc 2*(‖x‖+q) ≤ 2*(M*(1+B/Real.sqrt 3)) := by linarith only [hcost]
       _ = _ := by ring

/-- The half-difference set contains an explicit neighborhood of the origin. -/
theorem covariance_halfDiff_ball (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∃ b : ℝ, 0 < b ∧ Metric.closedBall (0 : Space n) b ⊆ halfDiff (covarianceClass A k δ M) := by
  let D := spectralDeficit v a k
  let d := 2/(Real.sqrt 3 * δ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hden : 0 < 2+d*‖D‖ := by positivity
  refine ⟨M/(2+d*‖D‖),div_pos hM hden,?_⟩
  intro x hx
  have bound : ‖x‖*(2+d*‖D‖) ≤ M := (le_div_iff₀ hden).mp (by simpa using hx)
  apply realizable_differences hA hf k hδ
  change 2*‖x‖ + d*‖D x‖ ≤ M
  nlinarith only [bound,mul_le_mul_of_nonneg_left (D.le_opNorm x) hd]

section Identification
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]

private theorem scale_norm_bound (u b : ℝ) (hu : 0 ≤ u) (hb : 0 ≤ b) : b/(1+u)*u ≤ b := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith

omit [FiniteDimensional ℝ G] in
/-- Equation (3.4), exact identification for the original covariance model. -/
theorem covariance_noiseless_identification (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) :
    VectorRisk.risk (covarianceClass A k δ M) O T 0 = 0 ↔ O.ker ≤ T.ker := by
  let K := covarianceClass A k δ M
  obtain ⟨b,hb,hball⟩ := covariance_halfDiff_ball hA hf k hδ hM
  constructor
  · intro hr x hx
    let s := b/(1+‖x‖)
    have hs : 0 < s := by dsimp [s]; positivity
    have hm : s • x ∈ halfDiff K := hball (by
      simpa [Metric.mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
        using scale_norm_bound ‖x‖ b (norm_nonneg _) hb.le)
    have ho : O x = 0 := hx
    have h := VectorRisk.ambiguity_le_vector_risk covarianceClass_compact O T hm
      (ε := 0) (by simp [ho])
    rw [hr,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hs] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hs) (norm_nonneg _))
  · intro h
    obtain ⟨L,hL⟩ := VectorRisk.factor_on_kernel O.toLinearMap T.toLinearMap h
    have hd : VectorRisk.bounds K O T 0 L 0 := by
      refine ⟨le_rfl,fun x _ e he => ?_⟩
      have hz : e=0 := norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
      have heq : L (O x) = T x := hL x
      simp [hz,heq]
    have lb : BddBelow {r | ∃ f : F → G, Measurable f ∧ VectorRisk.bounds K O T 0 f r} :=
      ⟨0,fun _ ⟨_,_,p⟩ => p.1⟩
    exact le_antisymm (csInf_le lb ⟨L,L.continuous.measurable,hd⟩)
      (le_csInf ⟨0,L,L.continuous.measurable,hd⟩ (fun _ ⟨_,_,p⟩ => p.1))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [BorelSpace F] [BorelSpace G] in
/-- Positive noise forces positive risk for every nonzero target map. -/
theorem covariance_noisy_risk_pos (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M ε : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hε : 0 < ε)
    (O : Space n →L[ℝ] F) {T : Space n →L[ℝ] G} (hn : T ≠ 0) :
    0 < VectorRisk.risk (covarianceClass A k δ M) O T ε := by
  obtain ⟨b,hb,hball⟩ := covariance_halfDiff_ball hA hf k hδ hM
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  let s := min (b/(1+‖x‖)) (ε/(1+‖O x‖))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left (b/(1+‖x‖)) (ε/(1+‖O x‖)))
    (norm_nonneg x)).trans (scale_norm_bound _ _ (norm_nonneg x) hb.le)
  have h2 := (mul_le_mul_of_nonneg_right (min_le_right (b/(1+‖x‖)) (ε/(1+‖O x‖)))
    (norm_nonneg (O x))).trans (scale_norm_bound _ _ (norm_nonneg _) hε.le)
  have hm : s • x ∈ halfDiff (covarianceClass A k δ M) := hball (by
    simpa [Metric.mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_pos hs] using (show s*‖x‖ ≤ b from h1))
  apply lt_of_lt_of_le _ (VectorRisk.ambiguity_le_vector_risk covarianceClass_compact O T hm (ε := ε)
    (by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hs] using (show s*‖O x‖≤ε from h2)))
  exact norm_pos_iff.mpr (by simpa using smul_ne_zero hs.ne' hx)

end Identification
end Paper
