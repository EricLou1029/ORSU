import Paper.KLBlockDeviation
import Paper.KLFiniteTests
import Paper.KLProjectedCovariance
import Paper.KLLipschitzGaussian
import Paper.KLRadius

/-! Applying Gaussian concentration to an entire finite family of covariance
tests. The mean input is the expected norm of the actual projected error. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
attribute [local instance 2000] dualTopology operatorTopology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {d n : ℕ}

def testSupSqrt (μ : Measure E) (u : Fin d → StrongDual ℝ E) : TestSpace d →L[ℝ] (Fin d → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap.comp (testSqrt μ u)

theorem testSupSqrt_norm_le (μ : Measure E) [IsGaussian μ] (cent : ∫ x, x ∂μ = 0)
    (u : Fin d → StrongDual ℝ E) (unit : ∀ i, ‖u i‖ ≤ 1) :
    ‖testSupSqrt μ u‖ ≤ √‖population μ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro g
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (sqrt_nonneg _) (norm_nonneg g))).mpr
  intro i
  exact (((EuclideanSpace.proj i).comp (testSqrt μ u)).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (test_row_radius μ cent u i (unit i)) (norm_nonneg g))

theorem blockError_integrable (T : TestSpace d →L[ℝ] (Fin d → ℝ))
    (C : StrongDual ℝ (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    Integrable (blockError (n:=n) T C) (stdGaussian (GaussianBlock n d)) := by
  let γ := stdGaussian (TestSpace d)
  let ν := γ.map T
  have maplaw : HasLaw T ν γ := ⟨T.continuous.aemeasurable, rfl⟩
  have row (i : Fin n) : HasLaw (fun g : GaussianBlock n d => blockSample T g i) ν
      (stdGaussian (GaussianBlock n d)) :=
    maplaw.comp (((measurePreserving_eval (fun _ : Fin n => γ) i).comp
      (blockRows_measurePreserving n d)).hasLaw)
  exact ((integrable_empirical ν IsGaussian.memLp_two_id _ row).sub (integrable_const C)).norm

theorem projected_good_of_mean (μ : Measure E) [IsGaussian μ] (cent : ∫ x, x ∂μ = 0)
    (spos : 0 < ‖population μ‖) (hn : 0 < n)
    (u : Fin d → StrongDual ℝ E) (unit : ∀ i, ‖u i‖ ≤ 1)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) :
    let γ := stdGaussian (GaussianBlock n d)
    let T := testSupSqrt μ u
    let C := population (μ.map (ContinuousLinearMap.pi u))
    let w := ∫ x, ‖x‖ ∂μ
    let s := ‖population μ‖
    (∫ g, blockError T C g ∂γ) ≤ a*(w*√(s/n)+w^2/n) →
    1-exp (-t) ≤ γ.real {g | blockError T C g ≤ (4*a+12)*s*fourTerms n (effectiveRank μ) t} := by
  intro γ T C w s avg
  let Y := blockError (n:=n) T C
  let L : ℝ≥0 := ⟨(√(n:ℝ))⁻¹ * ‖T‖, by positivity⟩
  have fi : Integrable Y γ := blockError_integrable T C
  have f0 (g) : 0 ≤ Y g := (empirical (blockSample T g)-C).opNorm_nonneg
  have h := KLLipschitzGaussian.sqrt_deviation_tail f0 fi C.opNorm_nonneg
    (blockError_lipschitz T C) (show 0 < t by linarith)
  let m := ∫ g, Y g ∂γ
  let b := (4*a+12)*s*fourTerms n (effectiveRank μ) t
  have comp : m+2*(L:ℝ)*√(2*t)*√(‖C‖+m)+2*(L:ℝ)^2*t ≤ b :=
    projected_threshold_le hn spos C.opNorm_nonneg (sup_test_population_norm_le μ cent u unit)
      (integral_nonneg (fun x : E => norm_nonneg x)) ha (integral_nonneg f0) L.coe_nonneg
      (by linarith) avg
      (mul_le_mul_of_nonneg_left (testSupSqrt_norm_le μ cent u unit) (by positivity))
  have bad : γ.real {g | b < Y g} ≤ exp (-t) :=
    (measureReal_mono (fun g (hg : b < Y g) => comp.trans_lt hg)).trans h
  have plus := measureReal_add_measureReal_compl₀ (μ:=γ)
    (nullMeasurableSet_le fi.aemeasurable (aemeasurable_const (b:=b)))
  rw [probReal_univ, show {g | Y g ≤ b}ᶜ = {g | b < Y g} by ext; simp] at plus
  change 1-exp (-t) ≤ γ.real {g | Y g ≤ b}
  linarith only [bad,plus]

end Paper.KLCovariance
