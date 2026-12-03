import Paper.FixedRiskCertificate

/-! Recovery of each limiting tuple by nearby actual states with a common datum. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric Filter PaperGeometry LocalGraph VectorRisk
open scoped RealInnerProductSpace Pointwise Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
variable (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)

private theorem direction_repair (u h : E) (X : E →L[ℝ] F)
    (hX : ‖LocalGraph.residual c.H c.L X‖<1) :
    ∀ᶠ δ : ℝ in 𝓝 0, X u∈directions c.H c.L (u+δ • h) := by
  by_cases hu : u=0
  · subst u; simpa using (Eventually.of_forall (fun δ : ℝ => zero_direction c (δ • h)) :
      ∀ᶠ δ : ℝ in 𝓝 0, (0:F)∈directions c.H c.L (δ • h))
  let v (δ : ℝ) := u+δ • h
  let a (δ : ℝ) := ⟪u,v δ⟫
  let d (δ : ℝ) := X u-X (v δ)
  let Y (δ : ℝ) := X+(a δ)⁻¹ • InnerProductSpace.rankOne ℝ (d δ) u
  have v0 : v 0=u := by simp [v]
  have a0 : a 0≠0 := by simpa [a,v0] using hu
  have cV : Continuous v := by dsimp [v]; fun_prop
  have cA : Continuous a := continuous_const.inner cV
  have cD : Continuous d := continuous_const.sub (X.continuous.comp cV)
  have cY : ContinuousAt Y 0 := continuousAt_const.add
    ((cA.continuousAt.inv₀ a0).smul (((InnerProductSpace.rankOne ℝ).continuous.comp cD).clm_apply continuous_const).continuousAt)
  have y0 : Y 0=X := by simp [Y,d,v0]
  have cR : Continuous (fun Y' : E →L[ℝ] F => ‖LocalGraph.residual c.H c.L Y'‖) :=
    ((continuous_id.clm_comp_const c.H).sub (continuous_id.const_clm_comp c.L)).norm
  have ha := cA.continuousAt.eventually_ne a0
  have hr := (cR.continuousAt.comp cY).eventually_lt continuousAt_const (by simpa only [Function.comp_apply,y0] using hX)
  filter_upwards [ha,hr] with δ nz lt
  refine ⟨Y δ,lt.le,?_⟩
  change X (v δ)+(a δ)⁻¹ • (InnerProductSpace.rankOne ℝ (d δ) u (v δ))=X u
  rw [InnerProductSpace.rankOne_apply]
  change X (v δ)+(a δ)⁻¹ • (a δ • (X u-X (v δ)))=X u
  rw [inv_smul_smul₀ nz]; abel

omit [FiniteDimensional ℝ N] [FiniteDimensional ℝ G] in
/-- A single shrunken limiting parameter can be moved to the prescribed datum.
The head correction is allowed to depend on the parameter. -/
theorem perturbed_member {ν θ : ℝ} (_hν : 0≤ν) (hθ : 0<θ) (ht : θ<1)
    (hdet : (headMap O).toLinearMap.ker≤(headMap T).toLinearMap.ker)
    (p : Witness E F N) (hp : p∈budget c ν) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      let w := evaluate p
      let y := θ • headMap O p.1+(δ*θ^2) • projected O w
      (y,nominal O T y+(δ*θ^2) • centered O T w)∈actualRelation c O T δ ν := by
  let a := θ • p.1
  let X := θ • p.2.1
  let w := (θ^2) • evaluate p
  let h := -Ellipsoid.pinv (headMap O) (disturbance O w)
  have a_lt : ‖a‖<c.M := by
    change ‖θ • p.1‖<c.M
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hθ]
    calc θ*‖p.1‖ ≤ θ*c.M := mul_le_mul_of_nonneg_left (by simpa using hp.1) hθ.le
         _ < c.M := by simpa using mul_lt_mul_of_pos_right ht c.amplitude_pos
  have x_lt : ‖LocalGraph.residual c.H c.L X‖<1 := by
    have he : LocalGraph.residual c.H c.L X=θ • LocalGraph.residual c.H c.L p.2.1 := by
      ext x; simp [LocalGraph.residual,X,smul_sub]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hθ]
    exact (mul_le_mul_of_nonneg_left hp.2.1 hθ.le).trans_lt (by simpa using ht)
  have xa : X a=w.fst := by
    change θ • (p.2.1 (θ • p.1))=(θ^2) • p.2.1 p.1
    rw [map_smul,smul_smul,pow_two]
  let x (δ : ℝ) := WithLp.toLp 2 (a+δ • h,δ • w.fst)
  have cx : Continuous x := (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.comp
    ((continuous_const.add (continuous_id.smul continuous_const)).prodMk (continuous_id.smul continuous_const))
  have at0 : ‖x 0‖<c.M := by
    have eq : ‖x 0‖=‖a‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [x]
    rwa [eq]
  have amp := cx.norm.continuousAt.eventually_lt continuousAt_const at0
  have rep := direction_repair c a h X x_lt
  have interval := Ioo_mem_nhdsGT (show 0<c.gap/2 by linarith [c.gap_pos])
  filter_upwards [interval,mem_nhdsWithin_of_mem_nhds amp,mem_nhdsWithin_of_mem_nhds rep] with δ hd ha hr
  have hδ := hd.1
  have gap : 2*δ<c.gap := by linarith [hd.2]
  have inside : x δ∈c.K δ := (c.graph δ hδ gap _ _ ha.le).1 (xa ▸ hr)
  let y := θ • headMap O p.1+(δ*θ^2) • projected O (evaluate p)
  have hn : ‖δ • w.snd‖≤ν*δ := by
    change ‖δ • ((θ^2) • p.2.2)‖≤_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hδ,abs_of_nonneg (sq_nonneg _)]
    have e : ‖p.2.2‖≤ν := by simpa using hp.2.2
    have st : θ^2≤1 := by nlinarith [(sq_le_sq₀ hθ.le zero_le_one).mpr ht.le]
    have le := (mul_le_mul st e (norm_nonneg _) zero_le_one).trans_eq (one_mul ν)
    simpa [mul_comm ν] using mul_le_mul_of_nonneg_left le hδ.le
  have data : O (x δ)+δ • w.snd=y := by
    rw [show O (x δ)+δ • w.snd=headMap O (a+δ • h)+δ • disturbance O w from state_data O _ _ _]
    rw [map_add]; simp only [map_smul]
    have ph : headMap O h= -projector O (disturbance O w) := by
      change headMap O (-_)=_; rw [map_neg,Ellipsoid.apply_pinv]; rfl
    rw [ph]; change _=θ • headMap O p.1+(δ*θ^2) • projected O (evaluate p)
    have q : projected O w=disturbance O w-projector O (disturbance O w) := rfl
    have ew : projected O w=(θ^2) • projected O (evaluate p) := map_smul .. 
    rw [mul_smul,←ew,q,smul_sub,smul_neg,show headMap O a=θ • headMap O p.1 from map_smul ..]; abel
  have cer := centered_error O T hdet (0:N →L[ℝ] G) (a+δ • h) w δ
  change T (x δ)-(nominal O T+(0:N →L[ℝ] G).comp (complement O)) (O (x δ)+δ • w.snd)=_ at cer
  rw [data] at cer
  simp only [ContinuousLinearMap.zero_comp,add_zero,zero_apply,sub_zero] at cer
  have ec : centered O T w=(θ^2) • centered O T (evaluate p) := map_smul ..
  rw [ec,smul_smul] at cer
  exact ⟨(x δ,δ • w.snd),⟨inside,by simpa using hn⟩,Prod.ext data (by
    change T (x δ)=nominal O T y+(δ*θ^2) • centered O T (evaluate p); rw [←cer]; abel)⟩

variable [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G]

theorem unrestricted_lower_eventually (hdet : (headMap O).toLinearMap.ker≤(headMap T).toLinearMap.ker)
    {ν l : ℝ} (hν : 0≤ν) (hlt : l<unrestrictedCoefficient c O T ν) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, l<risk (c.K δ) O T (ν*δ)/δ := by
  let R := unrestrictedCoefficient c O T ν
  have cc : ContinuousAt (fun θ : ℝ => θ^2*R) 1 := by fun_prop
  have ev := (continuousAt_const (y:=l)).eventually_lt cc (show l<1^2*R by simpa [R] using hlt)
  have select : ∀ᶠ θ : ℝ in 𝓝[<] 1, (0<θ ∧ θ<1) ∧ l<θ^2*R := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num),mem_nhdsWithin_of_mem_nhds ev] with θ h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨θ,⟨hθ,ht⟩,hbig⟩ := select.exists
  obtain ⟨uv,p,bud,rad,_⟩ := limiting_certificate c O T hν
  have all := Filter.eventually_all.mpr (fun i => perturbed_member c O T hν hθ ht hdet (p i) (bud i).1)
  filter_upwards [all,self_mem_nhdsWithin] with δ input pos
  have hδ : 0<δ := pos
  let y := θ • uv.1+(δ*θ^2) • uv.2
  let u (i : Fin (Module.finrank ℝ G+1)) := centered O T (evaluate (p i))
  let v (i : Fin (Module.finrank ℝ G+1)) := nominal O T y+(δ*θ^2) • u i
  have member (i) : (y,v i)∈actualRelation c O T δ ν := by
    have hb := (bud i).2
    have eu : headMap O (p i).1=uv.1 := congrArg Prod.fst hb
    have ev : projected O (evaluate (p i))=uv.2 := congrArg Prod.snd hb
    simpa only [eu,ev,y,v,u] using input i
  have hn : (c.K δ).Nonempty := by obtain ⟨⟨x,e⟩,he,_⟩ := member 0; exact ⟨x,he.1⟩
  have h := common_tuple_le c O T hn (mul_nonneg hν hδ.le) v y member
  change fiberRadius (range fun i => nominal O T y+(δ*θ^2) • u i)≤_ at h
  rw [tuple_affine _ _ (mul_pos hδ (sq_pos_of_pos hθ)),show fiberRadius (range u)=R from rad] at h
  apply (lt_div_iff₀ hδ).mpr
  exact (mul_lt_mul_of_pos_right hbig hδ).trans_le (by linarith only [h])

end Paper.FixedExperiment
