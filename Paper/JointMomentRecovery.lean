import Paper.JointMomentGauge

/-! An optimal dual decoder with the one-observation-trace constant in Appendix F. -/
noncomputable section
namespace Paper.JointMoment
open Set Real ScalarPrice GaussianClip Moment ExactLifts SpectralRecovery MeasureTheory ProbabilityTheory Target
open scoped Pointwise
variable {n m p : ℕ}

/-- The full-coordinate positive-noise certificate, in any chosen orthonormal frame. -/
theorem decoder_of_joint_gauge (E : Space n ≃ₗᵢ[ℝ] Space n)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p)
    {C K : Set (Space n)} (cp : IsCompact C) (cv : Convex ℝ C) (c0 : C∈nhds 0)
    (so : ∀ x∈C, ∀ y : Space n, (∀ i,|y i|≤|x i|) → y∈C) (sc : Convex ℝ (coordinateSquares C))
    (hk : IsCompact K) (hn : K.Nonempty) {M ε c : ℝ} (hm : 0<M) (he : 0<ε)
    (outer : ∀ x∈K, ‖x‖≤M ∧ E x∈C) (inner : E ⁻¹' C ⊆ (3:ℝ) • halfDiff K)
    (hgauss : ∀ (μ : Measure (Space n)) [IsGaussian μ], (∫ x,x ∂μ)=0 → marginalStd μ∈C →
      (∫ x,(gauge C x)^2 ∂μ)≤c^2) :
    let J := E.toContinuousLinearEquiv.toContinuousLinearMap
    ∃ L : Space m →L[ℝ] Space p, optimalDecoder J O T C M ε L ∧
      VectorRisk.bounds K O T ε L (3*√(1+c^2)*VectorRisk.risk K O T (ε/3)) := by
  intro J
  let B := coordinateSquares C
  let opt := primalOpt J O T B M ε
  let r := VectorRisk.risk K O T (ε/3)
  have rn : 0≤r := by
    simpa [r] using (VectorRisk.ambiguity_le_vector_risk hk O T (halfDiff_zero hn)
      (by simpa using (div_nonneg he.le (by norm_num) : 0≤ε/3) : ‖O 0‖≤ε/3))
  have fit (y : Space n) (cy : y∈C) (noise : ‖O (E.symm y)‖≤ε) : ‖T (E.symm y)‖≤3*r := by
    obtain ⟨z,hz,eq⟩ := inner (show E.symm y∈E ⁻¹' C by simpa using cy)
    change (3:ℝ) • z=E.symm y at eq
    rw [←eq,map_smul,norm_smul] at noise ⊢
    norm_num at noise ⊢
    exact VectorRisk.ambiguity_le_vector_risk hk O T hz ((le_div_iff₀ (by norm_num)).mpr (by linarith))
  have sy : ∀ x∈C, -x∈C := fun x hx => so x hx (-x) (fun i => by change |-(x i)|≤|x i|; simp)
  have ne : (interior C).Nonempty := ⟨0,mem_interior_iff_mem_nhds.mpr c0⟩
  obtain ⟨⟨⟨V,hV,eq⟩,_⟩,⟨⟨z,feas,value⟩,_⟩,cert⟩ := square_moment_recovery J O T cp cv sy ne so sc hm he
  obtain ⟨hp,_,noise,features⟩ := hV
  let μ := momentGaussian V hp
  let ν := μ.map J
  have center : (∫ x,x ∂ν)=0 := by
    rw [show ν=μ.map J from rfl,ContinuousLinearMap.integral_id_map IsGaussian.integrable_id _,momentGaussian_mean,map_zero]
  have std : marginalStd ν=WithLp.toLp 2 (fun i => √(squareMoment J V i)) := by
    ext i
    change √(∫ x,(x i)^2 ∂(μ.map J))=_
    rw [integral_map J.continuous.aemeasurable (by fun_prop),momentGaussian_coordinate]
  have gm := hgauss ν center (std ▸ ((coordinateSquares_sqrt so _).mp features).2)
  have eqG : (∫ x,(gauge C x)^2 ∂ν)=∫ x,(gauge C (J x))^2 ∂μ :=
    integral_map J.continuous.aemeasurable ((continuous_gauge cv c0).pow 2).aestronglyMeasurable
  rw [eqG] at gm
  have obs := (gaussian_sq_integrable μ O).div_const (ε^2)
  have ig := gaussian_gauge_integrable J μ cv c0
  have pt (x) : ‖T x‖^2 ≤ (3*r)^2*((gauge C (J x))^2+‖O x‖^2/ε^2) := by
    simpa [J] using joint_target_le cv cp c0 (O.comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (T.comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap) he (mul_nonneg (by norm_num) rn) fit (E x)
  have h := integral_mono (gaussian_sq_integrable μ T) ((ig.add obs).const_mul ((3*r)^2)) pt
  change (∫ x,‖T x‖^2 ∂μ)≤∫ x,(3*r)^2*((gauge C (J x))^2+‖O x‖^2/ε^2) ∂μ at h
  rw [momentGaussian_energy,integral_const_mul,integral_add ig obs,integral_div,momentGaussian_energy,eq] at h
  have mg := (div_le_one (sq_pos_of_pos he)).mpr noise
  have gg : √opt ≤ 3*√(1+c^2)*r := by
    apply (Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left (add_le_add gm mg) (sq_nonneg _)))).trans_eq
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (by norm_num : (0:ℝ)≤3) rn),add_comm (c^2)]
    ring
  have certificate := cert z feas value
  refine ⟨_,?_,⟨certificate.1.trans gg,fun x hx y hy => (certificate.2 x (outer x hx) y hy).trans gg⟩⟩
  simp only [optimalDecoder,if_neg he.ne']
  exact ⟨z,feas,value,rfl⟩
end Paper.JointMoment
