import Paper.Reporting
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.IdentDistrib

/-! The known-mean empirical second moment of the archive in §13. -/

noncomputable section
namespace Paper.GaussianArchive

open MeasureTheory ProbabilityTheory ScalarPrice Set
open scoped BigOperators
open scoped RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {N d : ℕ}

/-- Empirical covariance for samples with known mean zero, using divisor N. -/
def sampleCovariance (X : Fin N → Ω → Space d) (ω : Ω) : Endom d :=
  (N : ℝ)⁻¹ • ∑ i, InnerProductSpace.rankOne ℝ (X i ω) (X i ω)

omit [MeasurableSpace Ω] in
theorem sampleCovariance_positive (X : Fin N → Ω → Space d) (ω : Ω) :
    (sampleCovariance X ω).IsPositive :=
  (ContinuousLinearMap.isPositive_sum _ fun i _ =>
    InnerProductSpace.isPositive_rankOne_self (X i ω)).smul_of_nonneg (by positivity)

private theorem outer_continuous :
    Continuous (fun x : Space d => InnerProductSpace.rankOne ℝ x x) :=
  (InnerProductSpace.rankOne ℝ (E := Space d) (F := Space d)).continuous.clm_apply continuous_id

/-- The population second-moment operator, equal to covariance for centered samples. -/
def populationCovariance (μ : Measure Ω) (Y : Ω → Space d) : Endom d :=
  ∫ ω, InnerProductSpace.rankOne ℝ (Y ω) (Y ω) ∂μ

private theorem outer_integrable (μ : Measure Ω) {Y : Ω → Space d} (hY : MemLp Y 2 μ) :
    Integrable (fun ω => InnerProductSpace.rankOne ℝ (Y ω) (Y ω)) μ := by
  apply (integrable_norm_iff (outer_continuous.comp_aestronglyMeasurable hY.1)).mp
  simpa only [InnerProductSpace.norm_rankOne, pow_two] using hY.norm.integrable_sq

theorem populationCovariance_inner (μ : Measure Ω) {Y : Ω → Space d} (hY : MemLp Y 2 μ)
    (u v : Space d) : ⟪v,populationCovariance μ Y u⟫ = ∫ ω, ⟪Y ω,u⟫ * ⟪v,Y ω⟫ ∂μ := by
  let L := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Space d) u)
  have eq := L.integral_comp_comm (outer_integrable μ hY)
  change L (populationCovariance μ Y) = _
  rw [populationCovariance, ← eq]
  simp [L, InnerProductSpace.rankOne_apply]

theorem populationCovariance_positive (μ : Measure Ω) {Y : Ω → Space d} (hY : MemLp Y 2 μ) :
    (populationCovariance μ Y).IsPositive := by
  constructor
  · intro u v
    change ⟪populationCovariance μ Y u, v⟫ = ⟪u,populationCovariance μ Y v⟫
    rw [real_inner_comm, populationCovariance_inner μ hY, populationCovariance_inner μ hY]
    apply integral_congr_ae
    filter_upwards with ω
    rw [real_inner_comm (Y ω) v, real_inner_comm u (Y ω), mul_comm]
  · intro u
    change 0 ≤ ⟪populationCovariance μ Y u,u⟫
    rw [real_inner_comm, populationCovariance_inner μ hY]
    apply integral_nonneg
    intro ω
    change 0 ≤ ⟪Y ω,u⟫ * ⟪u,Y ω⟫
    rw [real_inner_comm u (Y ω)]
    exact mul_self_nonneg _

theorem populationCovariance_trace (μ : Measure Ω) {Y : Ω → Space d} (hY : MemLp Y 2 μ) :
    LinearMap.trace ℝ (Space d) (populationCovariance μ Y).toLinearMap = ∫ ω, ‖Y ω‖^2 ∂μ := by
  let L : Endom d →L[ℝ] ℝ :=
    ((LinearMap.trace ℝ (Space d)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  change L (populationCovariance μ Y) = _
  rw [populationCovariance, ← L.integral_comp_comm (outer_integrable μ hY)]
  apply integral_congr_ae
  filter_upwards with ω
  change LinearMap.trace ℝ (Space d) (InnerProductSpace.rankOne ℝ (Y ω) (Y ω)).toLinearMap = _
  rw [InnerProductSpace.trace_rankOne, real_inner_self_eq_norm_sq]

/-- Centered Gaussian draws with the same population covariance have identical laws. -/
theorem identDistrib_of_centered_covariance (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X Y : Ω → Space d} (hX : HasGaussianLaw X μ) (hY : HasGaussianLaw Y μ)
    (mx : ∫ ω, X ω ∂μ = 0) (my : ∫ ω, Y ω ∂μ = 0)
    (same : populationCovariance μ X = populationCovariance μ Y) : IdentDistrib X Y μ μ := by
  refine ⟨hX.aemeasurable, hY.aemeasurable, Measure.ext_of_charFun (funext fun u => ?_)⟩
  have moments {Z : Ω → Space d} (law : HasGaussianLaw Z μ) (zero : ∫ ω, Z ω ∂μ = 0) :
      (∫ ω, ⟪u,Z ω⟫ ∂μ) = 0 ∧
      variance (fun ω => ⟪u,Z ω⟫) μ = ⟪u,populationCovariance μ Z u⟫ := by
    have m : (∫ ω, ⟪u,Z ω⟫ ∂μ) = 0 := by rw [integral_inner law.integrable, zero, inner_zero_right]
    refine ⟨m, ?_⟩
    have am : AEMeasurable (fun ω => ⟪u,Z ω⟫) μ := (law.map_fun (innerSL ℝ u)).aemeasurable
    rw [variance_eq_integral am, m, populationCovariance_inner μ law.memLp_two]
    simp_rw [sub_zero, real_inner_comm (Z _) u, pow_two]
  obtain ⟨m₁,v₁⟩ := moments hX mx
  obtain ⟨m₂,v₂⟩ := moments hY my
  rw [hX.charFun_map_eq, hY.charFun_map_eq, m₁, m₂, v₁, v₂, same]

theorem sampleCovariance_measurable (X : Fin N → Ω → Space d)
    (hX : ∀ i, Measurable (X i)) : Measurable (sampleCovariance X) := by
  unfold sampleCovariance
  exact (measurable_const (a := (N : ℝ)⁻¹)).smul (Finset.measurable_fun_sum _ fun i _ =>
    outer_continuous.measurable.comp (hX i))

omit [MeasurableSpace Ω] in
theorem sampleCovariance_norm_le (X : Fin N → Ω → Space d) (ω : Ω) :
    ‖sampleCovariance X ω‖ ≤ (N : ℝ)⁻¹ * ∑ i, ‖X i ω‖ ^ 2 := by
  rw [sampleCovariance, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
  gcongr
  simpa only [InnerProductSpace.norm_rankOne, pow_two] using
    (norm_sum_le (s := Finset.univ) (fun i : Fin N => InnerProductSpace.rankOne ℝ (X i ω) (X i ω)))

/-- A first-moment radius under a common upper bound on the sample second moments. -/
theorem secondMoment_archive_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Space d) (hN : 0 < N) (C : Endom d) {α B : ℝ}
    (hα : 0 < α) (hB : 0 < B) (hX : ∀ i, MemLp (X i) 2 μ)
    (mom : ∀ i, ∫ ω, ‖X i ω‖^2 ∂μ ≤ B) :
    1-α ≤ μ.real {ω | ‖sampleCovariance X ω-C‖ ≤ ‖C‖+B/α} := by
  let f (ω : Ω) := (N : ℝ)⁻¹ * ∑ i, ‖X i ω‖^2
  have hint (i : Fin N) : Integrable (fun ω => ‖X i ω‖^2) μ :=
    (hX i).norm.integrable_sq
  have fi : Integrable f μ := (integrable_finsetSum _ fun i _ => hint i).const_mul _
  have f0 (ω : Ω) : 0 ≤ f ω := by dsimp [f]; positivity
  have fB : ∫ ω, f ω ∂μ ≤ B := by
    simp only [f, integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
    calc (N : ℝ)⁻¹ * ∑ i, ∫ ω, ‖X i ω‖^2 ∂μ
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, B := by gcongr with i; exact mom i
      _ = B := by simp [Nat.ne_of_gt hN]
  have tail := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ f0) fi (B/α)).trans fB
  have bad : μ.real {ω | B/α ≤ f ω} ≤ α := by
    apply (le_div_iff₀' (div_pos hB hα)).mpr at tail
    simpa [div_div_eq_mul_div, hB.ne', mul_comm] using tail
  have small : 1-α ≤ μ.real {ω | f ω < B/α} := by
    have hm : NullMeasurableSet {ω | B/α ≤ f ω} μ :=
      nullMeasurableSet_le aemeasurable_const fi.aemeasurable
    have hsum := measureReal_add_measureReal_compl₀ (μ := μ) hm
    rw [show {ω | B/α ≤ f ω}ᶜ = {ω | f ω < B/α} by ext; simp] at hsum
    simp only [probReal_univ] at hsum
    linarith
  apply small.trans (measureReal_mono _)
  intro ω h
  have hh : f ω < B/α := h
  have hn : ‖sampleCovariance X ω‖ ≤ f ω := sampleCovariance_norm_le X ω
  exact (norm_sub_le _ _).trans (by linarith)

/-- A covariance event obtained directly from Gaussian marginals with the same law.
The energy input is the trace of the actual population second moment. -/
theorem gaussian_trace_archive_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Space d) (i₀ : Fin N) (law : ∀ i, HasGaussianLaw (X i) μ)
    (same : ∀ i, IdentDistrib (X i) (X i₀) μ μ) {α B : ℝ} (hα : 0 < α) (hB : 0 < B)
    (scale : LinearMap.trace ℝ (Space d) (populationCovariance μ (X i₀)).toLinearMap ≤ B) :
    1-α ≤ μ.real {ω | ‖sampleCovariance X ω-populationCovariance μ (X i₀)‖
      ≤ ‖populationCovariance μ (X i₀)‖+B/α} := by
  apply secondMoment_archive_bound μ X (Nat.zero_lt_of_lt i₀.isLt) _ hα hB
    (fun i => (law i).memLp_two)
  intro i
  have eq := ((same i).comp (continuous_norm.pow 2).measurable).integral_eq
  rw [populationCovariance_trace μ (law i₀).memLp_two] at scale
  exact eq.le.trans scale

end Paper.GaussianArchive
