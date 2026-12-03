import Paper.GaussianArchiveSample
import Paper.KLCovariance
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Riesz identification of the Banach covariance operators with the
endomorphisms used for the archive in §13 and Appendix I. -/
noncomputable section
namespace Paper.GaussianArchive
open MeasureTheory ProbabilityTheory ScalarPrice KLCovariance
open scoped RealInnerProductSpace
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem riesz_norm {A : StrongDual ℝ (Space d) →L[ℝ] Space d} {B : Endom d}
    (paired : ∀ v, A (InnerProductSpace.toDual ℝ (Space d) v) = B v) : ‖A‖ = ‖B‖ := by
  apply le_antisymm
  · apply A.opNorm_le_bound B.opNorm_nonneg
    intro u
    obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective u
    rw [paired, LinearIsometryEquiv.norm_map]
    exact B.le_opNorm _
  · apply B.opNorm_le_bound A.opNorm_nonneg
    intro v
    rw [←paired]
    simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (InnerProductSpace.toDual ℝ (Space d) v)

theorem population_riesz_apply (P : Measure Ω) (μ : Measure (Space d)) [IsGaussian μ]
    {Y : Ω → Space d} (law : HasLaw Y μ P) (v : Space d) :
    population μ (InnerProductSpace.toDual ℝ (Space d) v) = populationCovariance P Y v := by
  have mem0 : MemLp id 2 (P.map Y) := law.map_eq ▸ IsGaussian.memLp_two_id (μ:=μ)
  have mem : MemLp Y 2 P := mem0.comp_of_map law.aemeasurable
  have hi : Integrable (fun ω => InnerProductSpace.rankOne ℝ (Y ω) (Y ω)) P := by
    have cont : Continuous (fun x : Space d => InnerProductSpace.rankOne ℝ x x) :=
      (InnerProductSpace.rankOne ℝ (E := Space d) (F := Space d)).continuous.clm_apply continuous_id
    apply (integrable_norm_iff (cont.comp_aestronglyMeasurable mem.1)).mp
    simpa only [InnerProductSpace.norm_rankOne, pow_two] using mem.norm.integrable_sq
  rw [population_apply μ IsGaussian.memLp_two_id, populationCovariance,
    ContinuousLinearMap.integral_apply hi]
  have eq := law.integral_comp (f := fun x => ⟪v,x⟫ • x) (by fun_prop)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [←eq]
  simp only [Function.comp_apply, InnerProductSpace.rankOne_apply,
    real_inner_comm v]

omit [MeasurableSpace Ω] in
theorem sample_riesz_apply (X : Fin n → Ω → Space d) (ω : Ω) (v : Space d) :
    empirical (fun i => X i ω) (InnerProductSpace.toDual ℝ (Space d) v) = sampleCovariance X ω v := by
  simp [empirical_apply, sampleCovariance, InnerProductSpace.toDual_apply_apply, real_inner_comm v]

theorem population_riesz_norm (P : Measure Ω) (μ : Measure (Space d)) [IsGaussian μ]
    {Y : Ω → Space d} (law : HasLaw Y μ P) : ‖population μ‖ = ‖populationCovariance P Y‖ :=
  riesz_norm (population_riesz_apply P μ law)

theorem error_riesz_norm (P : Measure Ω) (μ : Measure (Space d)) [IsGaussian μ]
    {Y : Ω → Space d} (law : HasLaw Y μ P) (X : Fin n → Ω → Space d) (ω : Ω) :
    ‖empirical (fun i => X i ω) - population μ‖ = ‖sampleCovariance X ω-populationCovariance P Y‖ := by
  apply riesz_norm
  intro v
  change empirical _ _ - population μ _ = sampleCovariance X ω v - populationCovariance P Y v
  rw [sample_riesz_apply, population_riesz_apply P μ law]

end Paper.GaussianArchive
