import Paper.FixedRiskCertificate

/-! Compactness of maximizing tuples and the upper fixed-experiment limit. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric Filter PaperGeometry LocalGraph VectorRisk
open scoped RealInnerProductSpace Pointwise Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
variable (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)

theorem factor_le_two (δ γ : ℝ) : factor δ γ≤2 := by
  unfold factor
  rw [div_le_iff₀ (by positivity)]; linarith [Real.sqrt_nonneg (1-4*(δ/γ)^2)]

theorem zero_state {δ : ℝ} (hδ : 0<δ) (hg : 2*δ<c.gap) : (0:HilbertPair E F)∈c.K δ := by
  have h := c.graph δ hδ hg 0 (0:F)
    (by simpa using c.amplitude_pos.le)
  change WithLp.toLp 2 ((0:E),(0:F))∈c.K δ
  simpa only [smul_zero] using h.1 (zero_direction c 0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] in
theorem extract_witness {δ ν : ℝ} (hδ : 0<δ) (hg : 2*δ<c.gap)
    {x : HilbertPair E F} (hx : x∈c.K δ) {noise : N} (hn : ‖noise‖≤ν*δ) :
    ∃ p : Witness E F N, ‖p.1‖≤c.M ∧ ‖LocalGraph.residual c.H c.L p.2.1‖≤factor δ c.gap ∧
      ‖p.2.2‖≤ν ∧ x=WithLp.toLp 2 (p.1,δ • (evaluate p).fst) ∧ noise=δ • (evaluate p).snd := by
  let u := x.fst
  let z := δ⁻¹ • x.snd
  have eq : WithLp.toLp 2 (u,δ • z)=x := by
    apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_inv_smul₀ hδ.ne' _)
  have hm := c.amplitude _ _ hx
  obtain ⟨z',⟨X,hX,hz⟩,ez⟩ := (c.graph δ hδ hg u z (eq ▸ hm)).2 (eq ▸ hx)
  let b := factor δ c.gap
  change b • z'=z at ez
  refine ⟨(u,b • X,δ⁻¹ • noise),(WithLp.norm_fst_le E x).trans hm,?_,?_,?_,(smul_inv_smul₀ hδ.ne' _).symm⟩
  · have e : LocalGraph.residual c.H c.L (b • X)=b • LocalGraph.residual c.H c.L X := by ext y; simp [LocalGraph.residual,smul_sub]
    change ‖LocalGraph.residual c.H c.L (b • X)‖≤b
    rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (factor_one_le _ _))]
    simpa using mul_le_mul_of_nonneg_left hX (zero_le_one.trans (factor_one_le _ _))
  · change ‖δ⁻¹ • noise‖≤ν
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ]
    simpa [mul_comm] using hn
  · change x=WithLp.toLp 2 (u,δ • (b • X u)); rw [hz,ez,eq]

variable [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G]

theorem positive_certificate (hdet : (headMap O).toLinearMap.ker≤(headMap T).toLinearMap.ker)
    {δ ν : ℝ} (hδ : 0<δ) (hg : 2*δ<c.gap) (hν : 0≤ν) :
    ∃ y : N, ∃ p : Fin (Module.finrank ℝ G+1) → Witness E F N,
      (∀ i, ‖(p i).1‖≤c.M ∧ ‖LocalGraph.residual c.H c.L (p i).2.1‖≤factor δ c.gap ∧
        ‖(p i).2.2‖≤ν ∧ headMap O (p i).1+δ • disturbance O (evaluate (p i))=y) ∧
      risk (c.K δ) O T (ν*δ)/δ=fiberRadius (range (fun i => centered O T (evaluate (p i)))) := by
  have hn := zero_state c hδ hg
  have he := mul_nonneg hν hδ.le
  have ar : (actualRelation c O T δ ν).Nonempty := ⟨_,mem_image_of_mem _
    (show ((0:HilbertPair E F),(0:N))∈c.K δ ×ˢ closedBall 0 (ν*δ) from ⟨hn,by simpa using he⟩)⟩
  obtain ⟨y,v,hv,rad,_⟩ := width_certificate (actual_compact c O T δ ν) ar
  have get (i) : ∃ p : Witness E F N, ‖p.1‖≤c.M ∧
      ‖LocalGraph.residual c.H c.L p.2.1‖≤factor δ c.gap ∧ ‖p.2.2‖≤ν ∧
      headMap O p.1+δ • disturbance O (evaluate p)=y ∧ v i=nominal O T y+δ • centered O T (evaluate p) := by
    obtain ⟨⟨x,e⟩,⟨hx,he⟩,eij⟩ := hv i
    obtain ⟨p,hu,hX,he',ex,ee⟩ := extract_witness c hδ hg hx (by simpa using he)
    have dy : O x+e=y := congrArg Prod.fst eij
    have tz : T x=v i := congrArg Prod.snd eij
    have dy' := state_data O p.1 (evaluate p) δ
    rw [←ex,←ee,dy] at dy'
    refine ⟨p,hu,hX,he',dy'.symm,?_⟩
    have cer := centered_error O T hdet (0:N →L[ℝ] G) p.1 (evaluate p) δ
    rw [←ex,←ee,dy,tz] at cer
    simp only [ContinuousLinearMap.zero_comp,add_zero,zero_apply,sub_zero] at cer
    rw [←cer]; abel
  choose p hu hX he' same target using get
  refine ⟨y,p,fun i => ⟨hu i,hX i,he' i,same i⟩,?_⟩
  rw [risk_width c O T ⟨0,hn⟩ he,←rad,funext target,tuple_affine _ _ hδ,mul_div_cancel_left₀ _ hδ.ne']

theorem unrestricted_upper_eventually (hdet : (headMap O).toLinearMap.ker≤(headMap T).toLinearMap.ker)
    {ν l : ℝ} (hν : 0≤ν) (hlt : unrestrictedCoefficient c O T ν<l) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, risk (c.K δ) O T (ν*δ)/δ<l := by
  classical
  by_contra hb
  have freq : ∃ᶠ δ : ℝ in 𝓝[>] 0, l≤risk (c.K δ) O T (ν*δ)/δ := by
    simpa only [Filter.Frequently,not_le] using hb
  have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ ∧ 2*δ<c.gap := by
    filter_upwards [Ioo_mem_nhdsGT (show 0<c.gap/2 by linarith [c.gap_pos])] with δ hd
    exact ⟨hd.1,by linarith [hd.2]⟩
  obtain ⟨d,hd,fail⟩ := exists_seq_forall_of_frequently (freq.and_eventually ev)
  choose y p good rad using fun n => positive_certificate c O T hdet (fail n).2.1 (fail n).2.2 hν
  let I := Fin (Module.finrank ℝ G+1)
  let B := closedBall (0:E) c.M ×ˢ (closedBall (0:E →L[ℝ] F) (2/c.gap) ×ˢ closedBall (0:N) ν)
  have inB (n : ℕ) (i : I) : p n i∈B := by
    obtain ⟨ha,hX,he,_⟩ := good n i
    refine ⟨by simpa using ha,?_,by simpa using he⟩
    have bound := (c.separation _).trans (hX.trans (factor_le_two _ _))
    have op : ‖(p n i).2.1‖≤2/c.gap := (le_div_iff₀ c.gap_pos).mpr (by rwa [mul_comm])
    simpa using op
  have comp : IsCompact B := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨q,hq,φ,hφ,hp⟩ := (isCompact_univ_pi (fun _ : I => comp)).tendsto_subseq
    (fun n i _ => inB n i)
  have seq0 : Tendsto (fun n => d (φ n)) atTop (𝓝 0) := (hd.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  have point (i : I) : Tendsto (fun n => p (φ n) i) atTop (𝓝 (q i)) :=
    ((continuous_apply i).tendsto _).comp hp
  have fe : Tendsto (fun n => factor (d (φ n)) c.gap) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun δ => factor δ c.gap) 0 := by unfold factor; fun_prop (disch := positivity)
    have h := hc.tendsto.comp seq0
    change Tendsto (fun n => factor (d (φ n)) c.gap) atTop (𝓝 (factor 0 c.gap)) at h
    rwa [show factor 0 c.gap=1 by norm_num [factor]] at h
  have cvR : Continuous (fun Z : E →L[ℝ] F => ‖LocalGraph.residual c.H c.L Z‖) :=
    ((continuous_id.clm_comp_const c.H).sub (continuous_id.const_clm_comp c.L)).norm
  have bud (i : I) : q i∈budget c ν := by
    have hm := hq i (mem_univ _)
    refine ⟨hm.1,?_,hm.2.2⟩
    exact le_of_tendsto_of_tendsto (((cvR.comp continuous_snd.fst).tendsto (q i)).comp (point i)) fe
      (Eventually.of_forall (fun n => (good (φ n) i).2.1))
  have original (i : I) : Tendsto (fun n => headMap O (p (φ n) i).1+
      d (φ n) • disturbance O (evaluate (p (φ n) i))) atTop (𝓝 (headMap O (q i).1)) := by
    have h := ((((headMap O).continuous.comp continuous_fst).tendsto (q i)).comp (point i)).add
      (seq0.smul (((disturbance O).continuous.comp continuous_evaluate).continuousAt.tendsto.comp (point i)))
    change Tendsto (fun n => headMap O (p (φ n) i).1+d (φ n) • disturbance O (evaluate (p (φ n) i))) atTop
      (𝓝 (headMap O (q i).1+(0:ℝ) • disturbance O (evaluate (q i)))) at h
    rwa [zero_smul,add_zero] at h
  have same (i : I) : headMap O (q i).1=headMap O (q 0).1 := by
    apply tendsto_nhds_unique (original i)
    apply (original 0).congr; intro n
    exact ((good _ 0).2.2.2).trans ((good _ i).2.2.2).symm
  have sameQ (i : I) : projected O (evaluate (q i))=projected O (evaluate (q 0)) := by
    have ct (j : I) := (((projected O).continuous.comp continuous_evaluate).tendsto (q j)).comp (point j)
    apply tendsto_nhds_unique (ct i)
    apply (ct 0).congr; intro n
    have eq := congrArg (complement O) (((good (φ n) 0).2.2.2).trans ((good (φ n) i).2.2.2).symm)
    simp only [map_add,complement_head,map_smul,zero_add] at eq
    exact (smul_right_injective _ (fail (φ n)).2.1.ne') eq
  let uv := (headMap O (q 0).1,projected O (evaluate (q 0)))
  let zz (i : I) := centered O T (evaluate (q i))
  have member (i : I) : (uv,zz i)∈limitingRelation c O T ν :=
    ⟨q i,bud i,Prod.ext (Prod.ext (same i) (sameQ i)) rfl⟩
  have hc := relation_compact c O T ν
  obtain ⟨_,_,_,_,hmax⟩ := width_certificate hc (relation_nonempty c O T hν)
  have bound : fiberRadius (range zz)≤unrestrictedCoefficient c O T ν := by
    refine (radius_mono_compact (U:={z | (uv,z)∈limitingRelation c O T ν}) (by rintro _ ⟨i,rfl⟩; exact member i) ?_).trans (hmax uv ⟨_,member 0⟩)
    exact (hc.image continuous_snd).of_isClosed_subset (hc.isClosed.preimage (continuous_const.prodMk continuous_id))
      (fun z hz => ⟨(uv,z),hz,rfl⟩)
  have conv : Tendsto (fun n i => centered O T (evaluate (p (φ n) i))) atTop (𝓝 zz) :=
    tendsto_pi_nhds.mpr (fun i => (((centered O T).continuous.comp continuous_evaluate).tendsto _).comp (point i))
  have cv := ((tuple_radius_continuous (G:=G) (Module.finrank ℝ G+1)).tendsto zz).comp conv
  have lb : l≤fiberRadius (range zz) := le_of_tendsto_of_tendsto tendsto_const_nhds cv
    (Eventually.of_forall (fun n => (fail (φ n)).1.trans_eq (rad (φ n))))
  exact (lt_of_le_of_lt bound hlt).not_ge lb

end Paper.FixedExperiment
