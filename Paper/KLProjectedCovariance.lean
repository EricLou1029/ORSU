import Paper.KLCovariance
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A linear contraction pushes a Gaussian covariance forward on both sides.
In particular the finite set of unit dual tests with its supremum norm
inherits the original bound on the covariance operator norm. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real
attribute [local instance 2000] dualTopology operatorTopology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem projected_covariance_pair (μ : Measure E) [IsGaussian μ] (T : E →L[ℝ] F)
    (v w : StrongDual ℝ F) :
    covarianceBilinDual (μ.map T) v w = covarianceBilinDual μ (v.comp T) (w.comp T) := by
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id, covariance_map]
  · rfl
  · exact v.continuous.aestronglyMeasurable
  · exact w.continuous.aestronglyMeasurable
  · exact T.continuous.aemeasurable

theorem projected_population_apply (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) (T : E →L[ℝ] F) (v : StrongDual ℝ F) :
    population (μ.map T) v = T (population μ (v.comp T)) := by
  have cent : ∫ y, y ∂μ.map T = 0 := by
    rw [ContinuousLinearMap.integral_id_map, mean, map_zero]
    exact IsGaussian.integrable_id
  obtain ⟨w,_,hw⟩ := exists_dual_vector'' ℝ (population (μ.map T) v - T (population μ (v.comp T)))
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply hw.symm.trans
  rw [map_sub, pairing_population _ cent, projected_covariance_pair]
  change _ - (w.comp T) (population μ (v.comp T)) = 0
  rw [pairing_population _ mean, sub_self]

theorem projected_population_norm_le (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (T : E →L[ℝ] F) (contract : ‖T‖ ≤ 1) : ‖population (μ.map T)‖ ≤ ‖population μ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (population μ).opNorm_nonneg
  intro v
  rw [projected_population_apply μ mean]
  calc
    _ ≤ ‖T‖ * ‖population μ (v.comp T)‖ := T.le_opNorm _
    _ ≤ ‖population μ (v.comp T)‖ := by
      simpa using mul_le_mul_of_nonneg_right contract (norm_nonneg (population μ (v.comp T)))
    _ ≤ ‖population μ‖ * ‖v.comp T‖ := (population μ).le_opNorm _
    _ ≤ ‖population μ‖ * ‖v‖ := by
      have vc : ‖v.comp T‖ ≤ ‖v‖ := (v.opNorm_comp_le T).trans
        (by simpa using mul_le_mul_of_nonneg_left contract v.opNorm_nonneg)
      exact mul_le_mul_of_nonneg_left vc (population μ).opNorm_nonneg

theorem sup_test_population_norm_le {d : ℕ} (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) (u : Fin d → StrongDual ℝ E) (unit : ∀ i, ‖u i‖ ≤ 1) :
    ‖population (μ.map (ContinuousLinearMap.pi u))‖ ≤ ‖population μ‖ := by
  apply projected_population_norm_le μ mean
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  exact ((u i).le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right (unit i) (norm_nonneg x))

theorem sup_test_population_coord {d : ℕ} (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) (u : Fin d → StrongDual ℝ E) (i j : Fin d) :
    (population (μ.map (ContinuousLinearMap.pi u)) (ContinuousLinearMap.proj i)) j =
      covarianceBilinDual μ (u i) (u j) := by
  rw [projected_population_apply μ mean]
  exact pairing_population μ mean (u i) (u j)

/-- In a finite supremum-norm space, a symmetric covariance-type operator
has norm equal to the maximum absolute value of its scalar entries. -/
theorem sup_operator_norm_eq_entries {d : ℕ}
    (T : StrongDual ℝ (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (symm : ∀ u v : StrongDual ℝ (Fin d → ℝ), v (T u) = u (T v)) :
    ‖T‖ = ‖fun i j : Fin d => (T (ContinuousLinearMap.proj i)) j‖ := by
  let δ (i : Fin d) : StrongDual ℝ (Fin d → ℝ) := ContinuousLinearMap.proj i
  let entries := fun i j : Fin d => T (δ i) j
  have hd (i : Fin d) : ‖δ i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa [δ] using norm_le_pi_norm x i
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg entries)
    intro u
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg entries) u.opNorm_nonneg)).mpr
    intro i
    change ‖δ i (T u)‖ ≤ _
    rw [symm]
    calc
      _ ≤ ‖u‖ * ‖T (δ i)‖ := u.le_opNorm _
      _ ≤ ‖u‖ * ‖entries‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm entries i) u.opNorm_nonneg
      _ = _ := mul_comm _ _
  · apply (pi_norm_le_iff_of_nonneg T.opNorm_nonneg).mpr
    intro i
    calc
      _ ≤ ‖T‖ * ‖δ i‖ := T.le_opNorm _
      _ ≤ ‖T‖ := by simpa using mul_le_mul_of_nonneg_left (hd i) T.opNorm_nonneg

theorem projected_error_norm {n d : ℕ} (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) (u : Fin d → StrongDual ℝ E) (x : Fin n → E) :
    ‖empirical (fun k => (ContinuousLinearMap.pi u) (x k)) -
        population (μ.map (ContinuousLinearMap.pi u))‖ =
      ‖fun i j : Fin d => u j ((empirical x - population μ) (u i))‖ := by
  let T := ContinuousLinearMap.pi u
  let ν := μ.map T
  let y := fun k => T (x k)
  have cent : ∫ z, z ∂ν = 0 := by
    dsimp [ν]
    rw [ContinuousLinearMap.integral_id_map, mean, map_zero]
    exact IsGaussian.integrable_id
  have symm (f g : StrongDual ℝ (Fin d → ℝ)) :
      g ((empirical y - population ν) f) = f ((empirical y - population ν) g) := by
    simp [empirical_apply, pairing_population ν cent, covarianceBilinDual_comm (μ:=ν) f g,
      mul_comm (f _) (g _)]
  rw [sup_operator_norm_eq_entries _ symm]
  congr 1
  funext i j
  simp [empirical_apply, pairing_population μ mean,
    Pi.smul_apply, T, ν, y, Finset.sum_apply]
  exact sup_test_population_coord μ mean u i j

end Paper.KLCovariance
