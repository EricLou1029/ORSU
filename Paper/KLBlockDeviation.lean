import Paper.KLLocalDeviation
import Paper.KLStandardBlock

/-! The square root of the shifted covariance error is Lipschitz on the
single Euclidean space supporting all the independent Gaussian rows. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n d : ℕ}
attribute [local instance 2000] dualTopology operatorTopology

def blockSample (T : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (g : GaussianBlock n d) (i : Fin n) :=
  T (blockRows g i)

def blockError (T : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (C : StrongDual ℝ E →L[ℝ] E)
    (g : GaussianBlock n d) := ‖empirical (blockSample T g) - C‖

theorem blockError_lipschitz (T : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (C : StrongDual ℝ E →L[ℝ] E) :
    LipschitzWith ⟨(√(n:ℝ))⁻¹ * ‖T‖, by positivity⟩
      (fun g : GaussianBlock n d => √(‖C‖ + blockError T C g)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  refine (sqrt_deviation_perturbation C (blockSample T x) (blockSample T y)).trans ?_
  have line (i : Fin n) : blockSample T x i - blockSample T y i = T (blockRows (x-y) i) :=
    (T.map_sub _ _).symm
  have energy : (∑ i, ‖blockSample T x i-blockSample T y i‖^2) ≤ ‖T‖^2 * ‖x-y‖^2 := by
    rw [blockRows_norm_sq (x-y), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [line, ←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) _
  calc _ ≤ √((n:ℝ)⁻¹ * (‖T‖^2 * ‖x-y‖^2)) :=
          sqrt_le_sqrt (mul_le_mul_of_nonneg_left energy (by positivity))
       _ = _ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          exact (mul_assoc _ _ _).symm

end Paper.KLCovariance
