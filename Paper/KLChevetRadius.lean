import Paper.KLCovariance
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! The empirical factor radius in conditional Chevet and the resulting scalar estimate. -/

noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real
attribute [local instance 2000] dualTopology operatorTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sample coefficients obtained by evaluation at a unit dual vector have Euclidean
radius controlled by the empirical covariance norm, with normalization restored. -/
theorem empirical_coefficients_radius {n : ℕ} (hn : 0 < n) (y : Fin n → E)
    (u : StrongDual ℝ E) (hu : ‖u‖ ≤ 1) :
    (∑ i, (u (y i))^2) ≤ (Real.sqrt ((n : ℝ) * ‖empirical y‖)) ^ 2 := by
  have h := u.le_opNorm (empirical y u)
  have h' := (empirical y).le_opNorm u
  have h₁ := mul_le_mul_of_nonneg_right hu (norm_nonneg (empirical y u))
  have h₂ := mul_le_mul_of_nonneg_left hu (norm_nonneg (empirical y))
  have paired : u (empirical y u) ≤ ‖empirical y‖ := by
    linarith [le_abs_self (u (empirical y u)), Real.norm_eq_abs (u (empirical y u))]
  have hpair : u (empirical y u) = (n : ℝ)⁻¹ * ∑ i, (u (y i))^2 := by
    simp [empirical_apply, pow_two]
  rw [hpair] at paired
  rw [Real.sq_sqrt (by positivity)]
  have p := mul_le_mul_of_nonneg_left paired (Nat.cast_nonneg (α := ℝ) n)
  simpa [←mul_assoc, Nat.ne_of_gt hn] using p

/-- Jensen for a nonnegative integrable function, including integrability of its square root. -/
theorem sqrt_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) (hn : ∀ x, 0 ≤ f x) :
    Integrable (fun x => Real.sqrt (f x)) P ∧
    (∫ x, Real.sqrt (f x) ∂P) ≤ Real.sqrt (∫ x, f x ∂P) := by
  have h : Integrable (fun x => Real.sqrt (f x)) P :=
    (hf.add (integrable_const 1)).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hf.1)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        change Real.sqrt (f x) ≤ f x + 1
        nlinarith [Real.sq_sqrt (hn x), sq_nonneg (Real.sqrt (f x) - 1)])
  exact ⟨h, Real.strictConcaveOn_sqrt.concaveOn.le_map_integral Real.continuous_sqrt.continuousOn
    isClosed_Ici (ae_of_all _ hn) hf h⟩

/-- Solve the square-root inequality for the expected covariance error. Here
`b` is a constant multiple of the Gaussian width divided by the square root of the sample size. -/
theorem expectation_self_bound {M s b : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (h : M ≤ b * (Real.sqrt (M + s) + Real.sqrt s)) :
    M ≤ b^2 + 4*b*Real.sqrt s := by
  have sq : Real.sqrt (M+s) ≤ Real.sqrt M + Real.sqrt s := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hM, Real.sq_sqrt hs, mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg s)]
  have lin := mul_le_mul_of_nonneg_left sq hb
  nlinarith [Real.sq_sqrt hM, sq_nonneg (Real.sqrt M - b)]

end Paper.KLCovariance
