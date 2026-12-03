import Paper.GaussianClipBlocks
import Paper.Model
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Transfer of the marginal estimates to arbitrary centered joint Gaussian measures. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice Set Real
open scoped NNReal ENNReal
variable {s : ℕ}

def variances (μ : Measure (Space s)) (i : Fin s) : ℝ≥0 :=
  ⟨∫ x : Space s, (x i)^2 ∂μ,integral_nonneg (fun x => sq_nonneg (x i))⟩

theorem centered_coordinate_law (μ : Measure (Space s)) [IsGaussian μ] (centered : ∫ x, x ∂μ=0)
    (i : Fin s) : HasLaw (fun x : Space s => x i) (gaussianReal 0 (variances μ i)) μ := by
  let L : Space s →L[ℝ] ℝ := EuclideanSpace.proj (𝕜:=ℝ) i
  change HasLaw L _ _
  have hmean : (∫ x, L x ∂μ)=0 := by rw [L.integral_comp_id_comm IsGaussian.integrable_id,centered,map_zero]
  have hv : variance L μ=variances μ i := by
    rw [variance_eq_integral L.continuous.aemeasurable,hmean]
    simp [variances,L]; rfl
  refine ⟨L.continuous.aemeasurable,?_⟩
  rw [IsGaussian.map_eq_gaussianReal,hmean,hv,Real.toNNReal_coe]
end Paper.GaussianClip
