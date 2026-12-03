import Paper.KLCovariance
import Paper.KLDirectional

/-! Sharp chi-square concentration of the empirical covariance on every
fixed dual direction of a centered Gaussian in a separable real Banach space. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}

omit [IsProbabilityMeasure P] in
private theorem directional_law (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : StrongDual ℝ E) {X : Ω → E} (law : HasLaw X μ P) :
    HasLaw (fun ω => u (X ω)) (gaussianReal 0 (variance u μ).toNNReal) P := by
  have um : ∫ x, u x ∂μ = 0 := by
    rw [u.integral_comp_id_comm IsGaussian.integrable_id, mean, map_zero]
  exact HasLaw.comp ⟨u.continuous.measurable.aemeasurable,
    (IsGaussian.map_eq_gaussianReal u).trans (by rw [um])⟩ law

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω] in
private theorem empirical_form (u : StrongDual ℝ E) (X : Fin N → Ω → E) (ω : Ω) :
    u (empirical (fun i => X i ω) u) = (N:ℝ)⁻¹ * ∑ i, (u (X i ω))^2 := by
  simp [empirical_apply, smul_eq_mul, pow_two]

omit [IsProbabilityMeasure P] in
/-- In a covariance-null direction the empirical quadratic form is zero almost surely. -/
theorem directional_zero (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (X : Fin N → Ω → E) (laws : ∀ i, HasLaw (X i) μ P) (u : StrongDual ℝ E)
    (hu : u (population μ u) = 0) :
    ∀ᵐ ω ∂P, u (empirical (fun i => X i ω) u) = 0 := by
  rw [pairing_population μ mean, covarianceBilinDual_self_eq_variance
    (IsGaussian.memLp_two_id (μ := μ))] at hu
  have zero (i) : (fun ω => u (X i ω)) =ᵐ[P] fun _ => 0 := by
    apply HasLaw.ae_eq_of_dirac
    simpa [hu] using directional_law μ mean u (laws i)
  filter_upwards [ae_all_iff.mpr zero] with ω h
  simp [h]

/-- Relative upper and lower deviations on a fixed dual direction, with the
usual exact Chernoff exponent. No restriction on the dimension or covariance
rank is needed. The direction has positive population variance. -/
theorem directional_relative_tails (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (X : Fin N → Ω → E) (hN : 0 < N) (indep : iIndepFun X P)
    (laws : ∀ i, HasLaw (X i) μ P) (u : StrongDual ℝ E) (hu : 0 < u (population μ u))
    {s : ℝ} (hs : -1 < s) :
    let V := u (population μ u)
    let q := fun ω => u (empirical (fun i => X i ω) u)
    (0 ≤ s → P.real {ω | (1+s)*V ≤ q ω} ≤ exp ((N:ℝ)/2 * (log (1+s)-s))) ∧
    (s ≤ 0 → P.real {ω | q ω ≤ (1+s)*V} ≤ exp ((N:ℝ)/2 * (log (1+s)-s))) := by
  intro V q
  let σ := √V
  have vEq : variance u μ = V := by
    rw [← covarianceBilinDual_self_eq_variance (IsGaussian.memLp_two_id (μ := μ))]
    exact (pairing_population μ mean u u).symm
  have sig : 0 < σ := sqrt_pos.mpr hu
  have sq : σ^2 = V := sq_sqrt hu.le
  let Z := fun i ω => σ⁻¹ * u (X i ω)
  have std (i) : HasLaw (Z i) (gaussianReal 0 1) P := by
    have l := gaussianReal_const_mul (directional_law μ mean u (laws i)) σ⁻¹
    have var' : NNReal.mk ((σ⁻¹)^2) (sq_nonneg _) * (variance u μ).toNNReal = 1 := by
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one,
        vEq, inv_pow, sq, Real.toNNReal_of_nonneg (show 0 ≤ V from hu.le)]
      exact inv_mul_cancel₀ (show V ≠ 0 from hu.ne')
    rw [var', mul_zero] at l
    exact l
  have iz : iIndepFun Z P := indep.comp (fun _ (x : E) => σ⁻¹ * u x) (fun _ => by fun_prop)
  have nc : 0 < (N:ℝ) := by exact_mod_cast hN
  have stat (ω) : chiStatistic Z ω = (N:ℝ)*(q ω/V - 1) := by
    simp only [chiStatistic, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Z, mul_pow, ← Finset.mul_sum,
      inv_pow, sq, q, empirical_form]
    field_simp [hu.ne',nc.ne']
  have both := chi_relative_tails Z iz std hs
  constructor
  · intro sign
    apply le_trans (measureReal_mono _) (both.1 sign)
    intro ω h
    change (1+s)*V ≤ q ω at h
    change (N:ℝ)*s ≤ chiStatistic Z ω
    rw [stat, mul_le_mul_iff_right₀ nc]
    linarith [(le_div_iff₀ hu).mpr h]
  · intro sign
    apply le_trans (measureReal_mono _) (both.2 sign)
    intro ω h
    change q ω ≤ (1+s)*V at h
    change chiStatistic Z ω ≤ (N:ℝ)*s
    rw [stat, mul_le_mul_iff_right₀ nc]
    linarith [(div_le_iff₀ hu).mpr h]

/-- A fixed dual quadratic form admits a confidence radius of order
`√(t/N) + t/N` times its population variance. The shift `log 2` pays for
the two tails, giving failure probability at most `exp (-t)`. -/
theorem directional_absolute_tail (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (X : Fin N → Ω → E) (hN : 0 < N) (indep : iIndepFun X P)
    (laws : ∀ i, HasLaw (X i) μ P) (u : StrongDual ℝ E) (hu : 0 < u (population μ u))
    {t : ℝ} (ht : 0 ≤ t) :
    let V := u (population μ u)
    let q := fun ω => u (empirical (fun i => X i ω) u)
    let a := √(2*(t+log 2)/N)
    P.real {ω | V*(2*a + a^2) < |q ω - V|} ≤ exp (-t) := by
  intro V q a
  let z := t + log 2
  have zp : 0 < z := add_pos_of_nonneg_of_pos ht (log_pos (by norm_num))
  have nc : 0 < (N:ℝ) := by exact_mod_cast hN
  have an : 0 ≤ a := sqrt_nonneg _
  have na : (N:ℝ)*a^2 = 2*z := by
    dsimp [a,z]
    rw [sq_sqrt (div_nonneg (by positivity) nc.le)]
    field_simp
  have exponent {y : ℝ} (yp : 0 < y) (ey : (y-1)^2 = a^2) :
      exp ((N:ℝ)/2*(log (1+(y^2-1)) - (y^2-1))) ≤ exp (-z) := by
    apply exp_le_exp.mpr
    rw [show 1 + (y^2-1) = y^2 by ring, log_pow]
    have logbound := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos yp) nc.le
    have balance := congrArg (fun b : ℝ => (N:ℝ)*b) ey
    nlinarith only [logbound, balance, na]
  let U := {ω | V*(2*a+a^2) < q ω - V}
  let L := {ω | V*(2*a+a^2) < -(q ω - V)}
  have upper : P.real U ≤ exp (-z) := by
    have yp : 0 < 1+a := by linarith
    have sep : -1 < (1+a)^2-1 := by nlinarith [sq_pos_of_pos yp]
    have sign : 0 ≤ (1+a)^2-1 := by nlinarith [sq_nonneg a]
    have tail := (directional_relative_tails μ mean X hN indep laws u hu sep).1 sign
    apply (measureReal_mono (?_ : U ⊆ {ω | (1 + ((1+a)^2-1))*V ≤ q ω})).trans
      (tail.trans (exponent yp (by ring)))
    intro ω h
    change V*(2*a+a^2) < q ω - V at h
    change (1+((1+a)^2-1))*V ≤ q ω
    linarith only [h]
  have qn (ω) : 0 ≤ q ω := by rw [show q ω = _ from empirical_form u X ω]; positivity
  have lower : P.real L ≤ exp (-z) := by
    by_cases small : a < 1
    · have yp : 0 < 1-a := by linarith
      have sep : -1 < (1-a)^2-1 := by nlinarith [sq_pos_of_pos yp]
      have sign : (1-a)^2-1 ≤ 0 := by nlinarith [mul_nonneg an (sub_nonneg.mpr small.le)]
      have tail := (directional_relative_tails μ mean X hN indep laws u hu sep).2 sign
      apply (measureReal_mono (?_ : L ⊆ {ω | q ω ≤ (1+((1-a)^2-1))*V})).trans
        (tail.trans (exponent yp (by ring)))
      intro ω h
      change V*(2*a+a^2) < -(q ω-V) at h
      change q ω ≤ (1+((1-a)^2-1))*V
      nlinarith only [h, mul_nonneg hu.le (sq_nonneg a)]
    · have emp : L = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω h
        change V*(2*a+a^2) < -(q ω-V) at h
        nlinarith only [h, qn ω, mul_nonneg hu.le (sq_nonneg a),
          mul_nonneg hu.le (sub_nonneg.mpr (le_of_not_gt small)), hu]
      simp [emp, (exp_pos _).le]
  have sub : {ω | V*(2*a+a^2) < |q ω-V|} ⊆ U ∪ L := by
    intro ω h
    change V*(2*a+a^2) < |q ω-V| at h
    rw [abs_eq_max_neg] at h
    exact lt_max_iff.mp h
  calc _ ≤ P.real (U ∪ L) := measureReal_mono sub
       _ ≤ P.real U + P.real L := measureReal_union_le _ _
       _ ≤ exp (-z) + exp (-z) := add_le_add upper lower
       _ = _ := by simp [z, exp_add, exp_neg (log 2), exp_log (by norm_num : (0:ℝ)<2)]; ring

end Paper.KLCovariance
