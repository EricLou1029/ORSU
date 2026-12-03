import Paper

/-! An optimal dual decoder with the one-observation-trace constant in Appendix F. -/
noncomputable section
namespace Paper.JointMoment
open Set Real ScalarPrice GaussianClip Moment ExactLifts SpectralRecovery MeasureTheory ProbabilityTheory Target
open scoped Pointwise
variable {n m p : ℕ}

/-- The full-coordinate positive-noise certificate, in any chosen orthonormal frame. -/
theorem fresh_decoder_of_joint_gauge (E : Space n ≃ₗᵢ[ℝ] Space n)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p)
    {C K : Set (Space n)} (cp : IsCompact C) (cv : Convex ℝ C) (c0 : C∈nhds 0)
    (so : ∀ x∈C, ∀ y : Space n, (∀ i,|y i|≤|x i|) → y∈C) (sc : Convex ℝ (coordinateSquares C))
    (hk : IsCompact K) (hn : K.Nonempty) {M ε c : ℝ} (hm : 0<M) (he : 0<ε)
    (outer : ∀ x∈K, ‖x‖≤M ∧ E x∈C) (inner : E ⁻¹' C ⊆ (3:ℝ) • halfDiff K)
    (hgauss : ∀ (μ : Measure (Space n)) [IsGaussian μ], (∫ x,x ∂μ)=0 → marginalStd μ∈C →
      (∫ x,(gauge C x)^2 ∂μ)≤c^2) :
    let J := E.toContinuousLinearEquiv.toContinuousLinearMap
    ∀ L : Space m →L[ℝ] Space p, optimalDecoder J O T C M ε L →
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
  intro candidate candidate_is_optimal
  simp only [optimalDecoder,if_neg he.ne'] at candidate_is_optimal
  obtain ⟨w,hw,wvalue,rfl⟩ := candidate_is_optimal
  have pointwise := cert w hw wvalue
  exact ⟨pointwise.1.trans gg,fun x hx y hy => (pointwise.2 x (outer x hx) y hy).trans gg⟩
end Paper.JointMoment

noncomputable section
namespace Paper.JointMoment
open Set Real ScalarPrice GaussianClip Moment ExactLifts SpectralRecovery MeasureTheory ProbabilityTheory
  Target JointOuter DeepOuter OuterNesting PaperGeometry
open scoped Pointwise RealInnerProductSpace
variable {n R S r s t m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem fresh_joint_moment_all (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (I : Fin R ⊕ Fin S ≃ Fin n) (J : Fin r ⊕ Fin s ≃ Fin n)
    (bigHead : ∀ i,a k≤a (I (.inl i))) (bigTail : ∀ j,a (I (.inr j))<a k)
    (head : ∀ i,J (.inl i)≤k) (tail : ∀ j,k<J (.inr j))
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (he : 0<ε) (ι : Fin t ↪ Fin s)
    (deep : ∀ j,j∈range ι ↔ a (J (.inr j))<a k-2*δ) (j₀ : Fin t)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let E := (frameBasis hf.1).repr
    let C := E.symm ⁻¹' jointBody hf.1 I a δ M
    let B := Threshold.cauchy (fun j => a k-a (J (.inr (ι j)))) (fun i => a (J (.inl i))-a k)
    let K := covarianceClass A k δ M
    ∀ L : Space m →L[ℝ] Space p, optimalDecoder E.toContinuousLinearEquiv.toContinuousLinearMap O T C M ε L →
      VectorRisk.bounds K O T ε L (jointMultiplier ‖Threshold.schurMultiplier B‖*VectorRisk.risk K O T (ε/3)) := by
  intro E C B K
  let C₀ := jointBody hf.1 I a δ M
  let D := deepBody hf.1 J a k δ M
  let g := fun j => a k-a (J (.inr (ι j)))
  let α := fun i => a (J (.inl i))-a k
  let e := frameSplit hf.1 J
  let F := features e ι g δ M
  let F' := F.comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun j => J (.inr (ι j))
  let d := fun j => (2:ℝ)⁻¹*(g j/(δ*M))
  have ec (x : Space n) (i) : E x i=⟪v i,x⟫ := by
    rw [←frameBasis_apply hf.1]; exact OrthonormalBasis.repr_apply_apply ..
  have es (x : Space n) (i) : ⟪v i,E.symm x⟫=x i := by rw [←ec,E.apply_symm_apply]
  have gp (j) : 0<g j := by dsimp [g]; linarith [(deep (ι j)).mp (mem_range_self j)]
  have dpos (j) : 0≤d j := by dsimp [d]; positivity [gp j]
  have coord (x : Space n) (j) : (F' x) j=d j*x (f j) := by
    change 2⁻¹*(g j/(δ*M)*((frameSplit hf.1 J (E.symm x)).snd (ι j)))=(2⁻¹*(g j/(δ*M)))*x (f j)
    rw [tail_coordinate,es]; ring
  have form : D={x : Space n | ‖x‖≤M ∧ F x∈schurPrior B} := body_features hf k J head hd hm ι deep
  obtain ⟨cd,dh,hc'⟩ := joint_nesting hA hf k I J bigHead bigTail head tail hd.le hm.le
  have cd' : C ⊆ {x : Space n | ‖x‖≤M ∧ F' x∈schurPrior B} := by
    intro x hx
    have p : E.symm x∈D := cd hx
    rw [form] at p
    exact ⟨by simpa using p.1,p.2⟩
  have dc' : {x : Space n | ‖x‖≤M ∧ F' x∈schurPrior B} ⊆ (3:ℝ) • C := by
    rintro x ⟨xn,xf⟩
    have p : E.symm x∈D := by rw [form]; exact ⟨by simpa using xn,xf⟩
    obtain ⟨y,hy,ey⟩ := hc' (dh p)
    refine ⟨E y,show E.symm (E y)∈C₀ by simpa,?_⟩
    change (3:ℝ) • y=E.symm x at ey
    simpa only [map_smul,E.apply_symm_apply] using congrArg E ey
  obtain ⟨cp,cv⟩ := opBody_compact_convex (frameSplit hf.1 I) (fun i => a (I (.inl i))) (fun j => a (I (.inr j))) hd.le hm.le
  have cc : Convex ℝ C := cv.linear_preimage E.symm.toLinearMap
  have compact : IsCompact C := E.symm.toHomeomorph.isCompact_preimage.mpr cp
  have sb := opBody_nominal_solid hf.1 I (fun i=>a (I (.inl i))) (fun j=>a (I (.inr j))) hd.le hm.le
  have sol (x : Space n) (hx : x∈C) (y : Space n) (h : ∀ i,|y i|≤|x i|) : y∈C :=
    sb _ hx _ (fun i => by simpa only [es] using h i)
  have sq : coordinateSquares C=nominalSquares v '' C₀ := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E.symm x,hx,funext (fun i => by simp [nominalSquares,es])⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨E x,show E.symm (E x)∈C₀ by simpa,funext (fun i => ?_)⟩
      simp [nominalSquares,ec]
  have sc : Convex ℝ (coordinateSquares C) := sq ▸ opBody_nominal_square_convex hf.1 I
    (fun i=>a (I (.inl i))) (fun j=>a (I (.inr j))) hd.le hm.le
  obtain ⟨inc,inner⟩ := frameSplit_sandwich hA hf k I bigHead bigTail (δ:=δ) (M:=M)
  have middle : halfDiff K ⊆ C₀ := (halfDiff_subset_hull (fun _ hx => covarianceClass_neg hx)).trans (convexHull_min inc cv)
  obtain ⟨b,bp,ball⟩ := covariance_halfDiff_ball hA hf k hd hm
  have c0 : C∈nhds 0 := by
    apply Filter.mem_of_superset (Metric.closedBall_mem_nhds (0:Space n) bp)
    intro x hx; apply middle; apply ball
    simpa [Metric.mem_closedBall] using hx
  obtain ⟨i₀,zero⟩ : ∃ i, α i=0 := by
    obtain ⟨z,hz⟩ := J.surjective k
    rcases z with i|j
    · exact ⟨i,by simp [α,hz]⟩
    · exact False.elim ((ne_of_lt (tail j)) hz.symm)
  have outer (x : Space n) (hx : x∈K) : ‖x‖≤M ∧ E x∈C :=
    ⟨hx.1,show E.symm (E x)∈C₀ by simpa [C₀,jointBody] using inc hx⟩
  have inside : E ⁻¹' C ⊆ (3:ℝ) • halfDiff K := by
    intro x hx
    apply (mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (3:ℝ)≠0) _ _).mpr
    exact inner x (by simpa [C,jointBody] using hx)
  apply fresh_decoder_of_joint_gauge E O T compact cc c0 sol sc covarianceClass_compact
    ⟨0,zero_mem_covarianceClass hA hd.le hm.le⟩ hm he outer inside
  intro μ _ center st
  exact joint_gaussian C cc c0 sol g α gp (fun i => sub_nonneg.mpr (hf.2.1 (head i)))
    j₀ i₀ zero f d dpos F' coord hm cd' dc' μ center st
#print axioms fresh_joint_moment_all
end Paper.JointMoment
