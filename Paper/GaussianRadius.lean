import Paper.ClipGauge
import Paper.ThresholdNorm
/-! The Euclidean-radius branch of Theorem 9.2, without independence hypotheses. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Threshold Lorentz Set Real
open scoped Pointwise ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {s r : ℕ}

omit [IsProbabilityMeasure P] in
theorem marginal_second {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun ω => (X ω)^2) P ∧ ∫ ω, (X ω)^2 ∂P = v := by
  have m := memLp_id_gaussianReal' (μ:=0) (v:=v) 2 (by norm_num)
  rw [←hX.map_eq] at m
  have h2 : MemLp X 2 P := m.comp_of_map hX.aemeasurable
  refine ⟨h2.integrable_sq,?_⟩
  let f := fun x : ℝ => x^2
  have hm : Continuous f := by dsimp [f]; fun_prop
  change (∫ ω, (f ∘ X) ω ∂P)=_
  rw [hX.integral_comp hm.aestronglyMeasurable,←(scaled_law v).integral_comp hm.aestronglyMeasurable]
  simp only [Function.comp_def,f,mul_pow,integral_const_mul,standard_second,mul_one,Real.sq_sqrt (show (0:ℝ)≤v by positivity)]

theorem schur_euclidean (D : Mat s r) (i₀ : Fin r) (h : ∀ j, D j i₀=1) (j₀ : Fin s) (x : Vec s) :
    gauge (schurBody D) x ≤ ‖(WithLp.toLp 2 x : Space s)‖ ∧
      ‖(WithLp.toLp 2 x : Space s)‖ ≤ ‖schurMultiplier D‖*gauge (schurBody D) x := by
  let z : Space s := WithLp.toLp 2 x
  let q := ‖schurMultiplier D‖
  have qpos : 0<q := zero_lt_one.trans_le (one_le_multiplier D i₀ h j₀)
  constructor
  · by_cases h0 : ‖z‖=0
    · have hx : x=0 := congrArg WithLp.ofLp (norm_eq_zero.mp h0); simp [hx]
    apply gauge_le_of_mem (norm_nonneg _)
    apply (mem_smul_set_iff_inv_smul_mem₀ h0 _ _).mpr
    exact ball_subset_schur D i₀ h (‖z‖⁻¹ • z) (by simp [norm_smul,h0])
  · apply (div_le_iff₀' qpos).mp
    apply le_csInf (schur_absorbent D i₀ h).gauge_set_nonempty
    rintro t ⟨ht,y,hy,rfl⟩
    have hh := factor_radius_bound D (WithLp.toLp 2 y) hy
    change ‖t • (WithLp.toLp 2 y : Space s)‖/q ≤ t
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ qpos]
    exact mul_le_mul_of_nonneg_left hh ht.le

omit [IsProbabilityMeasure P] in
theorem euclidean_gaussian_bound (D : Mat s r) (i₀ : Fin r) (h : ∀ j,D j i₀=1) (j₀ : Fin s)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) :
    lpNorm (fun ω => gauge (schurBody D) (fun i => X i ω)) 2 P ≤
      ‖schurMultiplier D‖*gauge (schurBody D) (stdev v) := by
  let f := fun ω => (WithLp.toLp 2 (fun i => X i ω) : Space s)
  have hm : AEMeasurable f P := ((WithLp.linearEquiv 2 ℝ (Vec s)).symm.toLinearMap.continuous_of_finiteDimensional.measurable).comp_aemeasurable (aemeasurable_pi_lambda _ (fun i => (hX i).aemeasurable))
  have eq (ω) : ‖f ω‖^2=∑ i, (X i ω)^2 := EuclideanSpace.real_norm_sq_eq _
  have hz : MemLp (fun ω => ‖f ω‖) 2 P := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable.norm).mpr (by
    simp_rw [eq]; exact integrable_finsetSum _ (fun i _ => (marginal_second (hX i)).1))
  have le := lpNorm_mono_real (f:=fun ω => gauge (schurBody D) (fun i => X i ω)) hz (fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (gauge_nonneg _)]
    exact (schur_euclidean D i₀ h j₀ (fun i => X i ω)).1)
  apply le.trans; apply le_trans _ (schur_euclidean D i₀ h j₀ (stdev v)).2
  rw [lpNorm_two hm.aestronglyMeasurable.norm]; simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => (marginal_second (hX i)).1)]
  simp_rw [(marginal_second (hX _)).2]
  apply (Real.sqrt_le_iff).mpr ⟨norm_nonneg _,?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]; simp [stdev,Real.sq_sqrt]
end Paper.GaussianClip

