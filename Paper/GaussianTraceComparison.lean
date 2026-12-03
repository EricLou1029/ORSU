import Paper.GaussianArchiveSample
import Paper.KLGaussianMoment

/-! Comparison of the Euclidean trace and the first absolute moment appearing
in the effective rank of Koltchinskii and Lounici. -/
noncomputable section
namespace Paper.GaussianArchive
open MeasureTheory ProbabilityTheory ScalarPrice Real
open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The Euclidean trace is at most π/2 times the square of the Gaussian mean norm. -/
theorem gaussian_trace_le_mean_norm_sq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → Space d} (law : HasGaussianLaw Y μ) (center : ∫ ω, Y ω ∂μ = 0) :
    LinearMap.trace ℝ (Space d) (populationCovariance μ Y).toLinearMap ≤
      (π/2)*(∫ ω, ‖Y ω‖ ∂μ)^2 := by
  let absVec (x : Space d) : Space d := WithLp.toLp 2 (fun i => |x i|)
  let c := 2/√(2*π)
  have cp : 0 < c := by dsimp [c]; positivity
  have absNorm (x : Space d) : ‖absVec x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, absVec, sq_abs]
  have cont : Continuous absVec := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    exact continuous_pi (fun i => (EuclideanSpace.proj i).continuous.abs)
  have iv : Integrable (fun ω => absVec (Y ω)) μ := by
    apply (integrable_norm_iff (cont.comp_aestronglyMeasurable law.memLp_two.1)).mp
    simpa only [absNorm] using law.integrable.norm
  let m := ∫ ω, absVec (Y ω) ∂μ
  have hmean : ‖m‖ ≤ ∫ ω, ‖Y ω‖ ∂μ := by
    simpa only [m,absNorm] using norm_integral_le_integral_norm (μ:=μ) (fun ω => absVec (Y ω))
  have : IsGaussian (μ.map Y) := law.isGaussian_map
  have mzero : ∫ x, x ∂μ.map Y = 0 := by rwa [integral_map law.aemeasurable (by fun_prop)]
  have sig (i : Fin d) : variance (EuclideanSpace.proj (𝕜:=ℝ) i) (μ.map Y) = ∫ ω, (Y ω i)^2 ∂μ := by
    let L := EuclideanSpace.proj (𝕜:=ℝ) (ι := Fin d) i
    have z : (∫ x, L x ∂μ.map Y) = 0 := by
      rw [L.integral_comp_id_comm IsGaussian.integrable_id, mzero, map_zero]
    change variance L (μ.map Y) = _
    rw [variance_eq_integral L.continuous.measurable.aemeasurable, z,
      integral_map law.aemeasurable (by fun_prop)]
    simp [L]
  have cm (i : Fin d) : m i = √(∫ ω, (Y ω i)^2 ∂μ) * c := by
    let L := EuclideanSpace.proj (𝕜:=ℝ) (ι := Fin d) i
    have h := KLCovariance.centered_abs_projection (μ.map Y) mzero L
    rw [integral_map law.aemeasurable (by fun_prop), sig] at h
    change L (∫ ω, absVec (Y ω) ∂μ) = _
    rw [← L.integral_comp_comm iv]
    exact h
  have trace : LinearMap.trace ℝ (Space d) (populationCovariance μ Y).toLinearMap =
      ∑ i, ∫ ω, (Y ω i)^2 ∂μ := by
    rw [populationCovariance_trace μ law.memLp_two]
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integral_finsetSum _ (fun i _ => (law.map_fun (EuclideanSpace.proj i)).memLp_two.integrable_sq)
  have eq : ‖m‖^2 = LinearMap.trace ℝ (Space d) (populationCovariance μ Y).toLinearMap * c^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,trace,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [cm,mul_pow,Real.sq_sqrt (integral_nonneg (fun ω => sq_nonneg _))]
  have cs : c^2 = 2/π := by dsimp [c]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have sq := (sq_le_sq₀ (norm_nonneg _) (integral_nonneg fun ω => norm_nonneg _)).mpr hmean
  rw [eq, cs] at sq
  apply (le_div_iff₀ (by positivity : 0 < 2/π)).mpr at sq
  calc _ ≤ _ := sq
       _ = _ := by field_simp
end Paper.GaussianArchive
