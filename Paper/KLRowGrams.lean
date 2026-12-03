import Paper.KLFiniteTests

/-! The Euclidean row Gram matrix is the original Banach covariance
evaluated at the test functionals. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem inner_testRows {d : ℕ} (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : Fin d → StrongDual ℝ E) (i j : Fin d) :
    ⟪testRow μ u i,testRow μ u j⟫ = covarianceBilinDual μ (u i) (u j) := by
  let γ := stdGaussian (TestSpace d)
  let p (i : Fin d) := EuclideanSpace.proj (𝕜 := ℝ) i
  have eq := congrArg (fun ν => covariance (p i) (p j) ν) (testVector_law μ mean u)
  rw [covariance_map (p i).continuous.aestronglyMeasurable (p j).continuous.aestronglyMeasurable
    (testVector u).continuous.aemeasurable, covariance_map (p i).continuous.aestronglyMeasurable
    (p j).continuous.aestronglyMeasurable (testSqrt μ u).continuous.aemeasurable] at eq
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
  calc
    _ = covarianceBilin γ (testRow μ u i) (testRow μ u j) := by
      rw [show covarianceBilin γ = innerSL ℝ from covarianceBilin_stdGaussian]
      rfl
    _ = covariance (fun g => ⟪testRow μ u i,g⟫) (fun g => ⟪testRow μ u j,g⟫) γ :=
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id _ _
    _ = covariance (u i) (u j) μ := by
      simp only [inner_testRow]
      simpa [p, Function.comp_def, γ] using eq.symm

theorem centeredBlockErrors_eq {d n : ℕ} (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) (u : Fin d → StrongDual ℝ E) (g : GaussianBlock n d) (i j : Fin d) :
    testErrors μ u (fun k => testSqrt μ u (blockRows g k)) i j =
    (n : ℝ)⁻¹ * ∑ k, ⟪testRow μ u i, blockRows g k⟫ * ⟪testRow μ u j, blockRows g k⟫
      - ⟪testRow μ u i,testRow μ u j⟫ := by
  rw [inner_testRows μ mean u i j]
  simp [testErrors, testCov]

end Paper.KLCovariance
