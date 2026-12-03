import Paper.LorentzMoments
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The finite-sequence 4-concavity assertion in Appendix G. -/
noncomputable section
namespace Paper.Lorentz
open MeasureTheory Real
open scoped ENNReal

private theorem count_two {k : ℕ} (f : Fin k → ℝ) :
    lpNorm f 2 Measure.count=√(∑ j,(f j)^2) := by
  have m : Measurable f := measurable_of_countable _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) m.aestronglyMeasurable,
    integral_count,Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs]

/-- With the Lorentz norm of x written as √(Φ(x²)), both fourth roots
are displayed explicitly. Counting measure cancels the list normalization. -/
theorem finite_four_concavity {n k : ℕ} (x : Fin k → Fin n → ℝ) :
    √(√(∑ j,(√(phi (fun i => x j i^2)))^4)) ≤
      √(√65)*√(phi (fun i => (√(√(∑ j,x j i^4)))^2)) := by
  let Y (i : Fin n) (j : Fin k) := x j i^2
  have mem (i) : MemLp (Y i) 2 Measure.count := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (∑ j,‖Y i j‖)
    exact Filter.Eventually.of_forall (fun j => Finset.single_le_sum (fun l _ => norm_nonneg (Y i l)) (Finset.mem_univ j))
  have h := (envelope_moments Y mem (fun i j => sq_nonneg _)).2
  simp only [count_two] at h
  have p (i : Fin n) : (∑ j,(Y i j)^2)=(∑ j,x j i^4) := by
    apply Finset.sum_congr rfl; intro j _; dsimp [Y]; ring
  have a (j : Fin k) : (√(phi (fun i => x j i^2)))^4=(phi (fun i => Y i j))^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (phi_nonneg (fun i => sq_nonneg _))]
  simp_rw [a,Real.sq_sqrt (Real.sqrt_nonneg _)]
  simp_rw [p] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul (Real.sqrt_nonneg _) _)
end Paper.Lorentz
