import Paper.GaussianArchiveVariance
import Paper.ArchiveReporting

/-! A sample-to-report guarantee with a first-moment radius. -/
noncomputable section
namespace Paper.GaussianArchive
open MeasureTheory ProbabilityTheory ScalarPrice Set

/-- A common event for every rank, minimax decoder and admissible state and
noise in Appendix I. The archive probability is obtained from the actual
sample. This first-moment radius also applies to dependent observations with
the same marginal law. For centered observations the population second moment
in the conclusion is the covariance. -/
theorem gaussian_simultaneous_coverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N d : ℕ} (X : Fin N → Ω → Space d)
    (i₀ : Fin N) (meas : ∀ i, Measurable (X i)) (law : ∀ i, HasGaussianLaw (X i) μ)
    (same : ∀ i, IdentDistrib (X i) (X i₀) μ μ)
    {α β B ξ : ℝ} (hα : 0 < α) (hB : 0 < B)
    (scale : LinearMap.trace ℝ (Space d) (populationCovariance μ (X i₀)).toLinearMap ≤ B)
    (radius : ‖populationCovariance μ (X i₀)‖ + B/α ≤ ξ)
    {P : Set Ω} (hp : MeasurableSet P) (physical : 1-β ≤ μ.real P) :
    let C := populationCovariance μ (X i₀)
    let G := {ω | ‖sampleCovariance X ω-C‖ ≤ ξ} ∩ P
    MeasurableSet G ∧ max 0 (1-α-β) ≤ μ.real G ∧
      ∀ ω ∈ G, Reporting.allRecoveryBounds C (sampleCovariance X ω) ξ := by
  intro C G
  have hξ : 0 < ξ :=
    (add_pos_of_nonneg_of_pos (norm_nonneg _) (div_pos hB hα)).trans_le radius
  apply Reporting.archive_simultaneous μ C (sampleCovariance X)
    (populationCovariance_positive μ (law i₀).memLp_two) (sampleCovariance_positive X)
    (sampleCovariance_measurable X meas) hξ hp physical
  apply (gaussian_trace_archive_bound μ X i₀ law same hα hB scale).trans
  exact measureReal_mono (fun ω h => le_trans h radius)

/-- A sample-size dependent alternative based on a deterministic population
trace upper bound. The sampling hypotheses yield the archive probability.
No independence between archive and physical data is required. -/
theorem gaussian_iid_trace_coverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N d : ℕ} (X : Fin N → Ω → Space d)
    (i₀ : Fin N) (meas : ∀ i, Measurable (X i)) (law : ∀ i, HasGaussianLaw (X i) μ)
    (mean : ∀ i, ∫ ω, X i ω ∂μ = 0) (ind : iIndepFun X μ)
    (cov : ∀ i, populationCovariance μ (X i) = populationCovariance μ (X i₀))
    {α β B : ℝ} (hα : 0 < α) (hB : 0 < B)
    (scale : LinearMap.trace ℝ (Space d) (populationCovariance μ (X i₀)).toLinearMap ≤ B)
    {P : Set Ω} (hp : MeasurableSet P) (physical : 1-β ≤ μ.real P) :
    let C := populationCovariance μ (X i₀)
    let ξ := B*Real.sqrt (3/((N:ℝ)*α))
    let G := {ω | ‖sampleCovariance X ω-C‖ ≤ ξ} ∩ P
    MeasurableSet G ∧ max 0 (1-α-β) ≤ μ.real G ∧
      ∀ ω ∈ G, Reporting.allRecoveryBounds C (sampleCovariance X ω) ξ := by
  intro C ξ G
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i₀.isLt
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  exact Reporting.archive_simultaneous μ C _ (populationCovariance_positive μ (law i₀).memLp_two)
    (sampleCovariance_positive X) (sampleCovariance_measurable X meas) hξ hp physical
    (gaussian_archive_trace_radius μ X i₀ law mean ind cov hα hB scale)

end Paper.GaussianArchive
