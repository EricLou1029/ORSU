import Paper.GaussianArchiveSample
import Paper.GaussianClipBlocks
import Mathlib.Probability.Moments.Variance

/-! A second-moment check on the empirical operator error. The resulting
Chebyshev radius decreases at the inverse square root of the sample size. -/

noncomputable section
namespace Paper.GaussianArchive
open MeasureTheory ProbabilityTheory ScalarPrice Set
open scoped BigOperators RealInnerProductSpace ENNReal NNReal

variable {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private def entry (i j : Fin d) : Endom d →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ (Space d) (EuclideanSpace.basisFun (Fin d) ℝ j))

private theorem entry_outer (i j : Fin d) (x : Space d) :
    entry i j (InnerProductSpace.rankOne ℝ x x) = x j * x i := by
  change ⟪x, EuclideanSpace.basisFun (Fin d) ℝ j⟫ * x i = _
  rw [EuclideanSpace.inner_basisFun_real]

private theorem norm_sq_le_entries (T : Endom d) :
    ‖T‖ ^ 2 ≤ ∑ j, ∑ i, (entry i j T) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let h := ∑ j, ‖T (e j)‖^2
  have hn : 0 ≤ h := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound : ‖T‖ ≤ Real.sqrt h := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    have ex : ∑ j, x j • T (e j) = T x := by
      simpa [map_sum, map_smul, e] using congrArg T (e.sum_repr x)
    calc ‖T x‖ = ‖∑ j, x j • T (e j)‖ := congrArg norm ex.symm
      _ ≤ ∑ j, |x j| * ‖T (e j)‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          (norm_sum_le (s := Finset.univ) (fun j => x j • T (e j)))
      _ ≤ Real.sqrt (∑ j, |x j|^2) * Real.sqrt h :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
      _ = Real.sqrt h * ‖x‖ := by simp_rw [sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg x), mul_comm ‖x‖]
  have sq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr bound
  rw [Real.sq_sqrt hn] at sq
  change ‖T‖^2 ≤ ∑ j, ∑ i, (T (e j)) i ^ 2
  simpa only [h, EuclideanSpace.real_norm_sq_eq] using sq

private theorem centered_mean_square (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Fin N → Ω → ℝ) (i₀ : Fin N) (lp : ∀ i, MemLp (Y i) 2 μ)
    (same : ∀ i, IdentDistrib (Y i) (Y i₀) μ μ)
    (indep : ∀ i j, i≠j → IndepFun (Y i) (Y j) μ) :
    ∫ ω, ((N : ℝ)⁻¹ * (∑ i, Y i ω) - ∫ ω, Y i₀ ω ∂μ)^2 ∂μ =
      variance (Y i₀) μ / N := by
  let avg : Ω → ℝ := (N : ℝ)⁻¹ • ∑ i, Y i
  have hz : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i₀.isLt).ne'
  have integ (i) := (lp i).integrable (by norm_num)
  have msum : MemLp (∑ i, Y i) 2 μ := by
    have eq : (∑ i, Y i) = (fun ω => ∑ i, Y i ω) := by funext; simp
    rw [eq]
    exact memLp_finsetSum _ fun i _ => lp i
  have mavg : MemLp avg 2 μ := msum.const_smul (N : ℝ)⁻¹
  have mean : ∫ ω, avg ω ∂μ = ∫ ω, Y i₀ ω ∂μ := by
    simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, integral_const_mul,
      integral_finsetSum _ (fun i _ => integ i), fun i => (same i).integral_eq]
    simp [hz]
  have var : variance avg μ = variance (Y i₀) μ / N := by
    rw [variance_smul, IndepFun.variance_sum (fun i _ => lp i) (fun i _ j _ h => indep i j h)]
    simp_rw [fun i => (same i).variance_eq]
    simp [field]
  rw [variance_eq_integral mavg.aemeasurable, mean] at var
  simpa [avg] using var

private instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add]⟩

/-- Total variance of the entries of one outer product in the standard orthonormal basis. -/
def entryVariance (μ : Measure Ω) (Y : Ω → Space d) : ℝ :=
  ∑ j, ∑ i, variance (fun ω => Y ω j * Y ω i) μ

/-- Expected squared Hilbert–Schmidt error of the known-mean sample covariance. -/
theorem gaussian_sample_mean_square (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Space d) (i₀ : Fin N) (law : ∀ k, HasGaussianLaw (X k) μ)
    (ind : iIndepFun X μ) (same : ∀ k, IdentDistrib (X k) (X i₀) μ μ) :
    Integrable (fun ω => ‖sampleCovariance X ω - populationCovariance μ (X i₀)‖^2) μ ∧
    ∫ ω, ‖sampleCovariance X ω - populationCovariance μ (X i₀)‖^2 ∂μ ≤
      entryVariance μ (X i₀) / N := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let Y (i j : Fin d) (k : Fin N) (ω : Ω) := X k ω j * X k ω i
  let C := populationCovariance μ (X i₀)
  let err (i j : Fin d) (ω : Ω) := entry i j (sampleCovariance X ω - C)
  have coord (i j : Fin d) (ω : Ω) :
      err i j ω = (N : ℝ)⁻¹ * ∑ k, Y i j k ω - ∫ ω, Y i j i₀ ω ∂μ := by
    have pop := populationCovariance_inner μ (law i₀).memLp_two (e j) (e i)
    simp only [e, EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real] at pop
    change entry i j (sampleCovariance X ω - C) = _
    rw [map_sub]
    change entry i j (sampleCovariance X ω) - (C (e j)) i = _
    rw [show (C (e j)) i = ∫ ω, Y i j i₀ ω ∂μ from pop]
    simp only [sampleCovariance, map_smul, map_sum, entry_outer, smul_eq_mul, Y]
  have h4 (i : Fin d) (k : Fin N) : MemLp (fun ω => X k ω i) 4 μ :=
    ((law k).map_fun (EuclideanSpace.proj i)).memLp (by norm_num)
  have hlp (i j : Fin d) (k : Fin N) : MemLp (Y i j k) 2 μ := by
    exact (h4 i k).mul' (h4 j k)
  have prodM (i j : Fin d) : Measurable (fun x : Space d => x j * x i) :=
    ((EuclideanSpace.proj j).continuous.mul (EuclideanSpace.proj i).continuous).measurable
  have idist (i j : Fin d) (k : Fin N) : IdentDistrib (Y i j k) (Y i j i₀) μ μ :=
    (same k).comp (prodM i j)
  have eind (i j : Fin d) (k l : Fin N) (ne : k≠l) : IndepFun (Y i j k) (Y i j l) μ :=
    (ind.indepFun ne).comp (prodM i j) (prodM i j)
  have ei (i j : Fin d) : Integrable (fun ω => err i j ω ^ 2) μ := by
    simp_rw [coord]
    exact (((memLp_finsetSum _ (fun k _ => hlp i j k)).const_mul _).sub
      (memLp_const _)).integrable_sq
  have ee (i j : Fin d) : ∫ ω, err i j ω^2 ∂μ = variance (Y i j i₀) μ / N := by
    simp_rw [coord]
    exact centered_mean_square μ (Y i j) i₀ (hlp i j) (idist i j) (eind i j)
  let F (ω : Ω) := ∑ j, ∑ i, err i j ω^2
  have fi : Integrable F μ := integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => ei i j))
  have major (ω : Ω) : ‖sampleCovariance X ω - C‖^2 ≤ F ω := norm_sq_le_entries _
  have am : AEMeasurable (sampleCovariance X) μ := by
    unfold sampleCovariance
    exact (aemeasurable_const (b := (N : ℝ)⁻¹)).smul (Finset.aemeasurable_fun_sum _ fun k _ =>
      (((InnerProductSpace.rankOne ℝ (E := Space d) (F := Space d)).continuous.clm_apply
        continuous_id).measurable.comp_aemeasurable (law k).aemeasurable))
  have si : Integrable (fun ω => ‖sampleCovariance X ω-C‖^2) μ := by
    apply fi.mono' ((am.sub aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
    filter_upwards with ω
    change |‖sampleCovariance X ω-C‖^2| ≤ F ω
    rw [abs_of_nonneg (sq_nonneg _)]
    exact major ω
  refine ⟨si, (integral_mono si fi major).trans_eq ?_⟩
  simp only [F, integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun i _ => ei i j)),
    integral_finsetSum _ (fun i _ => ei i _), ee, entryVariance, Finset.sum_div, Y]

private theorem gaussian_entryVariance_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → Space d} (law : HasGaussianLaw Y μ) (mean : ∫ ω, Y ω ∂μ = 0) :
    entryVariance μ Y ≤ 3 * (LinearMap.trace ℝ (Space d)
      (populationCovariance μ Y).toLinearMap)^2 := by
  let z (i : Fin d) (ω : Ω) := Y ω i
  let v (i : Fin d) : ℝ≥0 := ⟨∫ ω, z i ω^2 ∂μ, integral_nonneg (fun ω => sq_nonneg _)⟩
  have laws (i : Fin d) : HasLaw (z i) (gaussianReal 0 (v i)) μ := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
    have gauss : HasGaussianLaw (z i) μ := law.map_fun L
    have m : ∫ ω, z i ω ∂μ = 0 := by
      change ∫ ω, L (Y ω) ∂μ = 0
      rw [L.integral_comp_comm law.integrable, mean, map_zero]
    have var : variance (z i) μ = v i := by
      rw [variance_eq_integral gauss.aemeasurable, m]
      simp only [sub_zero]
      rfl
    exact ⟨gauss.aemeasurable, by rw [gauss.map_eq_gaussianReal, m, var, Real.toNNReal_coe]⟩
  have m4 (i : Fin d) : MemLp (z i) 4 μ :=
    (law.map_fun (EuclideanSpace.proj i)).memLp (by norm_num)
  have lp (i j : Fin d) : MemLp (fun ω => z j ω * z i ω) 2 μ :=
    (m4 i).mul' (m4 j)
  have tr : (∑ i, (v i : ℝ)) = LinearMap.trace ℝ (Space d) (populationCovariance μ Y).toLinearMap := by
    rw [populationCovariance_trace μ law.memLp_two]
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact (integral_finsetSum _ (fun i _ => ((law.map_fun (EuclideanSpace.proj i)).memLp_two.integrable_sq))).symm
  have quart := GaussianClip.block_squared_residual z v laws (b := 0) (by norm_num)
  have sqfun : (fun ω => ∑ i, (z i ω-GaussianClip.clip (0*Real.sqrt (v i : ℝ)) (z i ω))^2) =
      (fun ω => ‖Y ω‖^2) := by
    funext ω
    simp [GaussianClip.clip, EuclideanSpace.real_norm_sq_eq, z]
  rw [sqfun, GaussianClip.lpNorm_two
    ((law.aemeasurable.norm.pow_const 2).aestronglyMeasurable), tr] at quart
  norm_num at quart
  have four : (∫ ω, (‖Y ω‖^2)^2 ∂μ) ≤ 3 * (LinearMap.trace ℝ (Space d)
      (populationCovariance μ Y).toLinearMap)^2 := by
    have := (Real.sqrt_le_iff.mp quart).2
    simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] using this
  apply le_trans _ four
  calc entryVariance μ Y ≤ ∑ j, ∑ i, ∫ ω, (z j ω * z i ω)^2 ∂μ := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        exact variance_le_expectation_sq (lp i j).1
    _ = ∫ ω, (‖Y ω‖^2)^2 ∂μ := by
        have eq (ω : Ω) : (‖Y ω‖^2)^2 = ∑ j, ∑ i, (z j ω * z i ω)^2 := by
          rw [EuclideanSpace.real_norm_sq_eq (Y ω),
            pow_two (∑ i, (Y ω i)^2), Finset.sum_mul]
          simp only [z, Finset.mul_sum, mul_pow]
        simp_rw [eq]
        rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => (lp i j).integrable_sq)]
        simp_rw [integral_finsetSum _ (fun i _ => (lp i _).integrable_sq)]

/-- A direct finite-sample covariance bound from independent centered Gaussian draws.
Its radius is proportional to the population trace, with Chebyshev confidence scaling. -/
theorem gaussian_trace_chebyshev (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Space d) (i₀ : Fin N) (law : ∀ k, HasGaussianLaw (X k) μ)
    (mean : ∫ ω, X i₀ ω ∂μ = 0) (ind : iIndepFun X μ)
    (same : ∀ k, IdentDistrib (X k) (X i₀) μ μ)
    {α ξ : ℝ} (hξ : 0 < ξ)
    (calibrate : 3*(LinearMap.trace ℝ (Space d) (populationCovariance μ (X i₀)).toLinearMap)^2
      ≤ α * (N : ℝ) * ξ^2) :
    1-α ≤ μ.real {ω | ‖sampleCovariance X ω-populationCovariance μ (X i₀)‖ ≤ ξ} := by
  let D (ω : Ω) := ‖sampleCovariance X ω-populationCovariance μ (X i₀)‖
  obtain ⟨im, bound⟩ := gaussian_sample_mean_square μ X i₀ law ind same
  have npos : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i₀.isLt
  have energy : (∫ ω, D ω^2 ∂μ) ≤ α*ξ^2 := by
    apply bound.trans
    apply (div_le_iff₀ npos).mpr
    exact (gaussian_entryVariance_le μ (law i₀) mean).trans (by linarith only [calibrate])
  let bad := {ω | ξ^2 ≤ D ω^2}
  have markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun ω => sq_nonneg (D ω))) im (ξ^2)
  have small : μ.real bad ≤ α := by
    apply (le_of_mul_le_mul_left _ (sq_pos_of_pos hξ))
    simpa [bad, mul_comm α] using markov.trans energy
  have hm : NullMeasurableSet bad μ := nullMeasurableSet_le aemeasurable_const im.aemeasurable
  have hsum := measureReal_add_measureReal_compl₀ (μ := μ) hm
  have complement : 1-α ≤ μ.real badᶜ := by rw [probReal_univ] at hsum; linarith
  apply complement.trans (measureReal_mono _)
  intro ω hw
  have less : D ω ^ 2 < ξ^2 := lt_of_not_ge (show ¬ ξ^2 ≤ D ω^2 from hw)
  change D ω ≤ ξ
  nlinarith

/-- With a known positive upper bound on the population trace, the archive radius
is explicit in the confidence parameter and number of independent samples. -/
theorem gaussian_archive_trace_radius (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Space d) (i₀ : Fin N) (law : ∀ k, HasGaussianLaw (X k) μ)
    (mean : ∀ k, ∫ ω, X k ω ∂μ = 0) (ind : iIndepFun X μ)
    (cov : ∀ k, populationCovariance μ (X k) = populationCovariance μ (X i₀))
    {α B : ℝ} (hα : 0 < α) (hB : 0 < B)
    (scale : LinearMap.trace ℝ (Space d) (populationCovariance μ (X i₀)).toLinearMap ≤ B) :
    1-α ≤ μ.real {ω | ‖sampleCovariance X ω-populationCovariance μ (X i₀)‖
      ≤ B*Real.sqrt (3/((N : ℝ)*α))} := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i₀.isLt
  have hp : (0 : ℝ) < 3 / ((N : ℝ)*α) := by positivity
  have tr0 : 0 ≤ LinearMap.trace ℝ (Space d) (populationCovariance μ (X i₀)).toLinearMap := by
    rw [populationCovariance_trace μ (law i₀).memLp_two]
    exact integral_nonneg (fun ω => sq_nonneg _)
  apply gaussian_trace_chebyshev μ X i₀ law (mean i₀) ind
    (fun k => identDistrib_of_centered_covariance μ (law k) (law i₀) (mean k) (mean i₀) (cov k))
    (mul_pos hB (Real.sqrt_pos.mpr hp))
  rw [mul_pow, Real.sq_sqrt hp.le]
  have eq : α * (N : ℝ) * (B^2 * (3/((N : ℝ)*α))) = 3*B^2 := by field_simp
  rw [eq]
  gcongr

end Paper.GaussianArchive
