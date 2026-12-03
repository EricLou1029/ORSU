import Paper.KLChevetIntegrate
import Paper.KLWeightedWidth

/-! Effective-rank upper bound for the mean covariance error on finite dual tests. -/

noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Matrix Paper.KLChevet
open scoped BigOperators
attribute [local instance 2000] dualTopology operatorTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem integrable_proj_norm {Ω H G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Measure Ω} [IsFiniteMeasure P]
    (T : H →L[ℝ] G) {f : Ω → H} (hf : Integrable f P) (h : H) :
    Integrable (fun x => ‖T (f x - h)‖) P :=
  (T.integrable_comp (hf.sub (integrable_const h))).norm

private theorem chevet_scalar_bound {N M s w : ℝ} (hN : 0 < N) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (hw : 0 ≤ w)
    (h : M ≤ 2 / N * (2 * √s * (√N * w) + 2 * (√N * √(M+s)) * w)) :
    M ≤ 16 * (w * √(s/N) + w^2/N) := by
  have hroot := Real.sqrt_pos.mpr hN
  have sq := Real.sq_sqrt hN.le
  have eq : 2 / N * (2 * √s * (√N * w) + 2 * (√N * √(M+s)) * w) =
      (4*w/√N) * (√(M+s) + √s) := by
    field_simp
    nlinarith only [congrArg (fun z => z * (4*w*(√(M+s)+√s))) sq]
  rw [eq] at h
  refine (expectation_self_bound hM hs (show 0 ≤ 4*w/√N by positivity) h).trans_eq ?_
  rw [Real.sqrt_div hs]
  field_simp
  nlinarith only [congrArg (fun z => z * (16*w^2)) sq,
    congrArg (fun z => z * (16*w*√s*√N)) sq]

/-- Uniform finite-test mean bound with the Gaussian effective-rank rate. The only
parameters are sample size, covariance operator norm, and the first norm moment. -/
theorem finite_expectation_le {n m : ℕ} (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) (hn : 0 < n) (hm : 0 < m)
    (u : Fin m → StrongDual ℝ E) (unit : ∀ j, ‖u j‖ ≤ 1) :
    (∫ x : Fin n → E, ‖entries u (empirical x - population μ)‖ ∂(Measure.pi fun _ => μ)) ≤
      16 * ((∫ x, ‖x‖ ∂μ) * Real.sqrt (‖population μ‖ / (n:ℝ)) + (∫ x, ‖x‖ ∂μ)^2/(n:ℝ)) := by
  have : NeZero (pairedSize m) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.mul_pos hm hm))⟩
  let ν := Measure.pi fun _ : Fin n => μ
  let Y (i : Fin n) (x : Fin n → E) := x i
  let s := ‖population μ‖
  let D (x : Fin n → E) := ‖entries u (empirical x - population μ)‖
  let M := ∫ x, D x ∂ν
  let w := ∫ x, ‖x‖ ∂μ
  let B := fun x : Fin n → E => Matrix.of (fun (j : Fin (pairedSize m)) (i : Fin n) =>
    secondTest u j (x i))
  let S := fun x : Fin n → E => Real.sqrt ((n:ℝ) * (D x + s))
  have hlaw (i : Fin n) : HasLaw (Y i) μ ν := (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw
  have hind : iIndepFun Y ν := iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hv (j : Fin (pairedSize m)) : ‖secondTest u j‖ ≤ 1 := by
    obtain ⟨i,hi⟩ := secondTest_mem u j
    rw [hi]; exact unit i
  have widthb := sample_width_integrable_le μ mean Y hlaw hind (secondTest u) hv
  change Integrable (fun x => width (B x)) ν ∧ (∫ x, width (B x) ∂ν) ≤ √(n:ℝ) * w at widthb
  have hD : Integrable D ν := integrable_proj_norm (H := StrongDual ℝ E →L[ℝ] E)
    (entries u) (integrable_empirical μ IsGaussian.memLp_two_id Y hlaw) (population μ)
  have Ds : Integrable (fun x => D x+s) ν := hD.add (integrable_const s)
  have hs : 0 ≤ s := (population μ).opNorm_nonneg
  have ds0 (x : Fin n → E) : 0 ≤ D x+s := add_nonneg (norm_nonneg _) hs
  have jens := sqrt_expectation Ds ds0
  have splitS (x : Fin n → E) : S x = √(n:ℝ) * √(D x+s) := Real.sqrt_mul (by positivity) _
  have hS : Integrable S ν := by
    simp_rw [show S = fun x => √(n:ℝ) * √(D x+s) from funext splitS]
    exact jens.1.const_mul _
  have meanS : (∫ x, S x ∂ν) ≤ √(n:ℝ) * √(M+s) := by
    simp_rw [splitS]
    rw [integral_const_mul]
    have := jens.2
    rw [integral_add hD (integrable_const s), integral_const] at this
    simpa [M] using mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (n:ℝ))
  have cond (y : Fin n → E) : (∫ x, ‖rawCross u x y‖ ∂ν) ≤ 2*√s*width (B y) + 2*S y*w := by
    simp_rw [rawCross_signed hm]
    apply conditional_chevet μ mean (signedTest u) (signedTest_unit u unit) (B y) (Real.sqrt_nonneg _)
    intro j
    obtain ⟨i,hi⟩ := secondTest_mem u j
    change ∑ k, (secondTest u j (y k))^2 ≤ _
    rw [hi]
    exact finite_empirical_radius hn u unit y (population μ) i
  have raw : (∫ z : (Fin n → E) × (Fin n → E), ‖rawCross u z.1 z.2‖ ∂ν.prod ν) ≤
      2*√s*(√(n:ℝ)*w) + 2*(√(n:ℝ)*√(M+s))*w := by
    rw [integral_rawCross_norm μ u]
    have h₁ := widthb.1.const_mul (2*√s)
    have h₂ := (hS.const_mul 2).mul_const w
    have intle := integral_mono (rawCross_integrable μ u).norm.integral_prod_right (h₁.add h₂) cond
    change _ ≤ ∫ x, 2*√s*width (B x) + 2*S x*w ∂ν at intle
    rw [integral_add h₁ h₂, integral_const_mul, integral_mul_const, integral_const_mul] at intle
    refine intle.trans (add_le_add (mul_le_mul_of_nonneg_left widthb.2 (by positivity)) ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left meanS (by norm_num))
      (integral_nonneg fun _ => norm_nonneg _)
  have Mbound := (projected_expectation_le_cross μ (entries u) mean hn).trans
    ((integral_entries_cross_add_le (n := n) μ u).trans
      (mul_le_mul_of_nonneg_left raw (show 0 ≤ 2/(n:ℝ) by positivity)))
  exact chevet_scalar_bound (Nat.cast_pos.mpr hn) (integral_nonneg fun _ => norm_nonneg _)
    hs (integral_nonneg fun _ => norm_nonneg _) Mbound

end Paper.KLCovariance
