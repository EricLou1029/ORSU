import Paper.CovarianceRank
/-! The covariance-rank branch in Theorem 8.1, including singular covariance. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Matrix Finset Set
open scoped RealInnerProductSpace ENNReal NNReal
variable {s r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem gaussian_rank_gauge (D : Mat s r) (i₀ : Fin r) (one : ∀ j, D j i₀=1)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) :
    lpNorm (fun ω => gauge (schurBody D) (fun i => X i ω)) 2 P ≤
      Real.sqrt ((show Matrix (Fin s) (Fin s) ℝ from fun i j => covariance (X i) (X j) P).rank) * gauge (schurBody D) (stdev v) := by
  classical
  have sqI (i) : MemLp (X i) 2 P := by
    have h := memLp_id_gaussianReal' (μ:=0) (v:=v i) 2 (by norm_num)
    rw [←(hX i).map_eq] at h
    exact h.comp_of_map (hX i).aemeasurable
  let f := fun i => (sqI i).toLp (X i)
  have ae (i) : ⇑(f i) =ᵐ[P] X i := (sqI i).coeFn_toLp
  have mean (i) : (∫ ω, X i ω ∂P)=0 := by
    simpa using (hX i).integral_eq
  have cov : Matrix.gram ℝ f = (show Matrix (Fin s) (Fin s) ℝ from fun i j => covariance (X i) (X j) P) := by
    ext i j
    rw [Matrix.gram_apply,MeasureTheory.L2.inner_def]
    simp only [covariance,mean,sub_zero]
    apply integral_congr_ae
    filter_upwards [ae i,ae j] with ω hi hj; simp [hi,hj,mul_comm]
  have norm (i) : ‖f i‖ = Real.sqrt (v i) := by
    have m2 := variance_id_gaussianReal (μ:=0) (v:=v i)
    rw [variance_eq_integral measurable_id.aemeasurable] at m2
    simp only [id_eq,integral_id_gaussianReal,sub_zero] at m2
    have hm := (hX i).integral_comp (show AEStronglyMeasurable (fun x:ℝ => x^2) (gaussianReal 0 (v i)) by fun_prop)
    have h : ‖f i‖^2=(v i:ℝ) := by
      rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
      refine Eq.trans (integral_congr_ae ?_) (hm.trans m2)
      filter_upwards [ae i] with ω hi; simp [hi,pow_two]
    simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h
  obtain ⟨R,hR,hr,hint,env⟩ := rank_envelope f
  let g := gauge (schurBody D) (stdev v)
  let Z ω := gauge (schurBody D) (fun i => X i ω)
  have gn : 0≤g := gauge_nonneg _
  have zm : AEStronglyMeasurable Z P := (schur_continuous D i₀ one).comp_aestronglyMeasurable
    (aemeasurable_pi_lambda _ (fun i => (hX i).aemeasurable)).aestronglyMeasurable
  have cmp : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ g*R ω := by
    filter_upwards [env,ae_all_iff.mpr ae] with ω h e
    rw [Real.norm_eq_abs,abs_of_nonneg (gauge_nonneg _)]
    calc Z ω ≤ gauge (schurBody D) (R ω • stdev v) := by
           apply schur_solid_gauge D i₀ one; intro i
           have b := h i
           rw [e i,norm] at b
           simpa [stdev,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (hr ω),abs_of_nonneg (Real.sqrt_nonneg _),mul_comm] using b
         _ = _ := by rw [gauge_smul_of_nonneg (hr ω)]; exact mul_comm .. 
  have gm : MemLp (fun ω => g*R ω) 2 P := hR.const_mul g
  have zlp := gm.mono' zm cmp
  rw [lpNorm_two zm]
  have est : (∫ ω, Z ω^2 ∂P) ≤ ∫ ω, (g*R ω)^2 ∂P := by
    apply integral_mono_ae ((memLp_two_iff_integrable_sq zm).mp zlp)
      ((memLp_two_iff_integrable_sq gm.aestronglyMeasurable).mp gm)
    filter_upwards [cmp] with ω h
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2
  calc _ ≤ Real.sqrt (∫ ω, (g*R ω)^2 ∂P) := Real.sqrt_le_sqrt est
       _ = _ := by
         simp only [mul_pow,integral_const_mul,hint,cov,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq gn]
         exact mul_comm .. 

end Paper.GaussianClip
