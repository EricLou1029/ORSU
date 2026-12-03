import Paper.KLLipschitzGaussian.SLT.GaussianLipConcen
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! One-sided concentration of arbitrary Lipschitz observables of a standard
Gaussian, including degenerate dimensions and Lipschitz constants. -/

noncomputable section
namespace Paper.KLLipschitzGaussian
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

private theorem stdGaussianE_eq (n : ℕ) :
    GaussianMeasure.stdGaussianE n = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  exact map_pi_eq_stdGaussian

/-- Upper tail around the true expectation, in exponential confidence units. -/
theorem upper_tail {n : ℕ} {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LipschitzWith L f) {t : ℝ} (ht : 0 < t) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    μ.real {x | (∫ y, f y ∂μ) + (L : ℝ) * √(2*t) < f x} ≤ exp (-t) := by
  intro μ
  have trivialCase (fixed : ∀ x, f x = f 0) :
      μ.real {x | (∫ y, f y ∂μ) + (L : ℝ) * √(2*t) < f x} ≤ exp (-t) := by
    have const : f = fun _ => f 0 := funext fixed
    have zero : {x | (∫ y, f y ∂μ) + (L : ℝ) * √(2*t) < f x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, notMem_empty, iff_false]
      rw [fixed x, show (∫ y, f y ∂μ) = f 0 by conv_lhs => rw [const]; simp]
      exact not_lt_of_ge (le_add_of_nonneg_right (mul_nonneg L.2 (Real.sqrt_nonneg _)))
    rw [zero, measureReal_empty]
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact trivialCase (fun x => congrArg f (Subsingleton.elim _ _))
  by_cases h0 : L = 0
  · subst L
    exact trivialCase (fun x => (LipschitzWith.zero_iff f).mp hf x 0)
  have hp : 0 < L := pos_iff_ne_zero.mpr h0
  have hs : 0 < (L : ℝ) * √(2*t) := by positivity
  have tail := GaussianLipConcen.gaussian_lipschitz_concentration_one_sided hn hp hf _ hs
  rw [stdGaussianE_eq] at tail
  have exponent : -((L : ℝ) * √(2*t))^2 / (2*(L : ℝ)^2) = -t := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [exponent] at tail
  apply le_trans (measureReal_mono (s₂ := {x | (L : ℝ) * √(2*t) ≤ f x - ∫ y, f y ∂μ}) ?_) tail
  intro x hx
  change (∫ y, f y ∂μ) + (L : ℝ) * √(2*t) < f x at hx
  change (L : ℝ) * √(2*t) ≤ f x - ∫ y, f y ∂μ
  linarith

/-- Coordinate-free form. Products of independent standard Gaussians can
therefore be expressed in any orthonormal frame before applying the bound. -/
theorem upper_tail_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {L : ℝ≥0} {f : H → ℝ}
    (hf : LipschitzWith L f) {t : ℝ} (ht : 0 < t) :
    (stdGaussian H).real {x | (∫ y, f y ∂stdGaussian H) + (L : ℝ) * √(2*t) < f x}
      ≤ exp (-t) := by
  let e := (stdOrthonormalBasis ℝ H).repr.symm
  have lip : LipschitzWith L (f ∘ e) := by
    simpa only [mul_one] using hf.comp e.isometry.lipschitz
  have law := stdGaussian_map e
  have mean : (∫ y, f (e y) ∂stdGaussian _) = ∫ y, f y ∂stdGaussian H := by
    rw [←law, integral_map e.continuous.measurable.aemeasurable hf.continuous.aestronglyMeasurable]
  have bound := upper_tail lip ht
  dsimp only [Function.comp_apply] at bound
  rw [mean] at bound
  let s := {x | (∫ y, f y ∂stdGaussian H) + (L : ℝ) * √(2*t) < f x}
  have ms : MeasurableSet s := measurableSet_lt measurable_const hf.continuous.measurable
  change (stdGaussian H).real s ≤ _
  rwa [←law, map_measureReal_apply e.continuous.measurable ms]

/-- Applying Gaussian concentration to the square root of a shifted
nonnegative error gives a one-sided bound around the expectation of the error. -/
theorem sqrt_deviation_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {f : H → ℝ} (f₀ : ∀ x, 0 ≤ f x) (fi : Integrable f (stdGaussian H))
    {s : ℝ} (hs : 0 ≤ s) {L : ℝ≥0} (lip : LipschitzWith L (fun x => √(s + f x)))
    {t : ℝ} (ht : 0 < t) :
    let μ := stdGaussian H
    let m := ∫ y, f y ∂μ
    μ.real {x | m + 2*(L : ℝ)*√(2*t)*√(s+m) + 2*(L : ℝ)^2*t < f x} ≤ exp (-t) := by
  intro μ m
  let g (x : H) := √(s + f x)
  have gs (x : H) : (g x)^2 = s+f x := Real.sq_sqrt (add_nonneg hs (f₀ x))
  have m2 : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq lip.continuous.aestronglyMeasurable).mpr
    change Integrable (fun x => (g x)^2) μ
    simp_rw [gs]
    exact (integrable_const s).add fi
  have squareMean : (∫ x, g x ∂μ)^2 ≤ s + m := by
    have var := variance_nonneg g μ
    rw [variance_eq_sub m2] at var
    change 0 ≤ (∫ x, (g x)^2 ∂μ) - _ at var
    simp_rw [gs] at var
    rw [integral_add (integrable_const _) fi, integral_const, probReal_univ, one_smul] at var
    exact sub_nonneg.mp var
  have meanBound : (∫ x, g x ∂μ) ≤ √(s+m) :=
    le_sqrt_of_sq_le squareMean
  have tail := upper_tail_hilbert lip ht
  apply le_trans (measureReal_mono ?_) tail
  intro x hx
  change m + 2*(L : ℝ)*√(2*t)*√(s+m) + 2*(L : ℝ)^2*t < f x at hx
  change (∫ y, g y ∂μ) + (L : ℝ)*√(2*t) < g x
  apply (add_le_add_left meanBound _).trans_lt
  have threshold : 0 ≤ √(s+m) + (L : ℝ)*√(2*t) := by positivity
  apply (sq_lt_sq₀ threshold (Real.sqrt_nonneg _)).mp
  have ms : 0 ≤ s + m := add_nonneg hs (integral_nonneg f₀)
  rw [add_sq, mul_pow, Real.sq_sqrt ms, Real.sq_sqrt (by positivity), gs]
  linarith only [hx]

end Paper.KLLipschitzGaussian
