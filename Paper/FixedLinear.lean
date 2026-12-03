import Paper.FixedExperiment

/-! Positive-radius estimates and the linear fixed-experiment limit of Theorem 11.5. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric Filter PaperGeometry LocalGraph VectorRisk
open scoped RealInnerProductSpace Pointwise Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
variable (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)

theorem factor_one_le (δ γ : ℝ) : 1≤factor δ γ := by
  have h : Real.sqrt (1-4*(δ/γ)^2)≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (δ/γ)])
  change 1≤2/(1+_)
  rw [le_div_iff₀ (show 0<1+Real.sqrt (1-4*(δ/γ)^2) by positivity)]; linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] in
theorem state_data (u : E) (w : HilbertPair F N) (s : ℝ) :
    O (WithLp.toLp 2 (u,s • w.fst))+s • w.snd=headMap O u+s • disturbance O w := by
  rw [split_apply,map_smul]; change _=_+s • (tailMap O w.fst+w.snd)
  rw [smul_add,add_assoc]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] [FiniteDimensional ℝ G] in
theorem centered_error (hdet : (headMap O).toLinearMap.ker ≤ (headMap T).toLinearMap.ker)
    (J : N →L[ℝ] G) (u : E) (w : HilbertPair F N) (s : ℝ) :
    T (WithLp.toLp 2 (u,s • w.fst))-
      (nominal O T+J.comp (complement O)) (O (WithLp.toLp 2 (u,s • w.fst))+s • w.snd)=
      s • (centered O T w-J (projected O w)) := by
  rw [state_data,split_apply,map_smul]
  simp only [add_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,
    nominal_exact O T hdet,complement_head,map_zero,smul_sub]
  change _=s • (tailMap T w.fst-nominal O T (disturbance O w))-s • J (complement O (disturbance O w))
  simp only [smul_sub,smul_add]; abel

theorem finite_linear_upper (hdet : (headMap O).toLinearMap.ker ≤ (headMap T).toLinearMap.ker)
    {ν δ : ℝ} (hν : 0≤ν) (hδ : 0<δ) (hg : 2*δ<c.gap) :
    linearRisk (c.K δ) O T (ν*δ) ≤ δ*factor δ c.gap*linearCoefficient c O T ν := by
  let b := factor δ c.gap
  have b1 : 1≤b := factor_one_le _ _
  have bp : 0<b := zero_lt_one.trans_le b1
  obtain ⟨J,hpos,hJ⟩ := coefficient_attained c O T hν
  apply csInf_le (show BddBelow {r | ∃ D : N →L[ℝ] G, bounds (c.K δ) O T (ν*δ) D r}
    from ⟨0,fun _ ⟨_,h⟩ => h.1⟩)
  refine ⟨nominal O T+J.comp (complement O),mul_nonneg (mul_pos hδ bp).le hpos,?_⟩
  intro x hx noise hnoise
  let u := x.fst
  let z := δ⁻¹ • x.snd
  have ex : WithLp.toLp 2 (u,δ • z)=x := by
    apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_inv_smul₀ hδ.ne' x.snd)
  have hm := c.amplitude δ x hx
  have outer := (c.graph δ hδ hg u z (ex ▸ hm)).2 (ex ▸ hx)
  obtain ⟨z',ht,ez⟩ := outer
  change b • z'=z at ez
  let w := WithLp.toLp 2 (z',(δ*b)⁻¹ • noise)
  have hw : w∈effectiveBody c ν := by
    refine ⟨⟨u,(WithLp.norm_fst_le E x).trans hm,ht⟩,?_⟩
    change ‖(δ*b)⁻¹ • noise‖≤ν
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mul_pos hδ bp)),inv_mul_le_iff₀ (mul_pos hδ bp)]
    exact hnoise.trans (by nlinarith only [mul_nonneg (mul_nonneg hν hδ.le) (sub_nonneg.mpr b1)])
  have eqx : WithLp.toLp 2 (u,(δ*b) • w.fst)=x := by
    change WithLp.toLp 2 (u,(δ*b) • z')=x
    rw [mul_smul,ez,ex]
  have eqe : (δ*b) • w.snd=noise := smul_inv_smul₀ (mul_pos hδ bp).ne' _
  have he := centered_error O T hdet J u w (δ*b)
  rw [eqx,eqe] at he
  rw [norm_sub_rev,he,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hδ bp)]
  exact mul_le_mul_of_nonneg_left (hJ w hw) (mul_pos hδ bp).le

def tilt (γ δ : ℝ) := Real.sqrt (1+(δ/γ)^2)

theorem tilt_one_le (γ δ : ℝ) : 1≤tilt γ δ := by
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (δ/γ)])

omit [FiniteDimensional ℝ N] [FiniteDimensional ℝ G] in
private theorem signed_data_bound {δ ν r : ℝ} (hδ : 0<δ) (hg : 2*δ<c.gap)
    (D : N →L[ℝ] G) (hr : bounds (c.K δ) O T (ν*δ) D r)
    (w : HilbertPair F N) (hw : w∈effectiveBody c ν) :
    δ*‖D (disturbance O w)-tailMap T w.fst‖ ≤ tilt c.gap δ*r := by
  let k := tilt c.gap δ
  have hk1 : 1≤k := tilt_one_le _ _
  have hk : 0<k := zero_lt_one.trans_le hk1
  let scale := k⁻¹
  have hscale : 0<scale := inv_pos.mpr hk
  have hscale1 : scale≤1 := inv_le_one_of_one_le₀ hk1
  obtain ⟨u,hu,X,hX,hz⟩ := hw.1
  let a := D (headMap O u)-headMap T u
  let b := D (disturbance O w)-tailMap T w.fst
  have raw (s : ℝ) (hs : |s|=1) :
      ‖scale • a + (scale*δ*s) • b‖≤r := by
    let z := w.fst
    have zbound := tail_norm c hw.1
    have q : ‖WithLp.toLp 2 (u,δ • (s • z))‖≤k*c.M := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_pos hk c.amplitude_pos).le).mp
      rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,show k^2=1+(δ/c.gap)^2 from Real.sq_sqrt (by positivity)]
      change ‖u‖^2+‖δ • (s • z)‖^2≤_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hδ,hs,one_mul,mul_pow]
      have z2 := (sq_le_sq₀ (norm_nonneg z) (div_nonneg c.amplitude_pos.le c.gap_pos.le)).mpr zbound
      have u2 := (sq_le_sq₀ (norm_nonneg _) c.amplitude_pos.le).mpr hu
      calc ‖u‖^2+δ^2*‖z‖^2 ≤ c.M^2+δ^2*(c.M/c.gap)^2 :=
             add_le_add u2 (mul_le_mul_of_nonneg_left z2 (sq_nonneg δ))
           _ = _ := by ring
    have scaled : WithLp.toLp 2 (scale • u,δ • (s • (scale • z)))=scale • WithLp.toLp 2 (u,δ • (s • z)) := by
      apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
      change δ • (s • (scale • z))=scale • (δ • (s • z)); simp only [smul_smul]; congr 1; ring
    have amp : ‖WithLp.toLp 2 (scale • u,δ • (s • (scale • z)))‖≤c.M := by
      rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos hscale]
      exact (mul_le_mul_of_nonneg_left q hscale.le).trans_eq (by dsimp [scale]; field_simp)
    have inside := (c.graph δ hδ hg (scale • u) (s • (scale • z)) amp).1
    have dir : s • (scale • z)∈directions c.H c.L (scale • u) := by
      refine ⟨s • X,?_,?_⟩
      · have eq : LocalGraph.residual c.H c.L (s • X)=s • LocalGraph.residual c.H c.L X := by
          ext y; simp [LocalGraph.residual,smul_sub]
        rw [eq,norm_smul,Real.norm_eq_abs,hs,one_mul]; exact hX
      · change s • X (scale • u)=s • (scale • z); rw [map_smul,hz]
    let e := scale • (δ • (s • w.snd))
    have noise : ‖e‖≤ν*δ := by
      change ‖scale • (δ • (s • w.snd))‖≤_
      simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hscale,abs_of_pos hδ,hs,one_mul]
      calc scale*(δ*‖w.snd‖) ≤ 1*(δ*ν) := mul_le_mul hscale1 (mul_le_mul_of_nonneg_left hw.2 hδ.le)
             (mul_nonneg hδ.le (norm_nonneg _)) zero_le_one
           _ = _ := by ring
    have h := hr.2 _ (inside dir) e noise
    rw [scaled,map_smul,map_smul,split_apply,split_apply,map_smul,map_smul,map_smul,map_smul] at h
    change ‖D (scale • (headMap O u+δ • (s • tailMap O z))+scale • (δ • (s • w.snd)))-
      scale • (headMap T u+δ • (s • tailMap T z))‖≤r at h
    have eq : scale • a+(scale*δ*s) • b=D (scale • (headMap O u+δ • (s • tailMap O z))+scale • (δ • (s • w.snd)))-
      scale • (headMap T u+δ • (s • tailMap T z)) := by
      change scale • (D (headMap O u)-headMap T u)+(scale*δ*s) • (D (tailMap O z+w.snd)-tailMap T z)=_
      simp only [map_add,map_smul,smul_add,smul_sub,smul_smul,mul_assoc]; abel
    rwa [eq]
  have plus := raw 1 (by norm_num)
  have minus := raw (-1) (by norm_num)
  simp only [mul_one,mul_neg_one,neg_smul,←sub_eq_add_neg] at plus minus
  have diff : (2:ℝ) • ((scale*δ) • b)=(scale • a+(scale*δ) • b)-(scale • a-(scale*δ) • b) := by
    rw [two_smul]; abel
  have bd := (norm_sub_le (scale • a+(scale*δ) • b) (scale • a-(scale*δ) • b)).trans (add_le_add plus minus)
  rw [←diff] at bd
  change ‖(2:ℝ) • ((scale*δ) • b)‖≤r+r at bd
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hscale hδ),abs_of_pos (by norm_num : (0:ℝ)<2)] at bd
  have hfirst : k⁻¹*(δ*‖b‖)≤r := by change scale*(δ*‖b‖)≤r; nlinarith only [bd]
  exact (inv_mul_le_iff₀ hk).mp hfirst

def correction (ν δ : ℝ) :=
  δ*‖Ellipsoid.pinv (headMap O)‖*(‖tailMap O‖/c.gap+ν/c.M)

theorem finite_linear_lower {ν δ : ℝ} (hν : 0≤ν) (hδ : 0<δ) (hg : 2*δ<c.gap) :
    δ*linearCoefficient c O T ν ≤ (tilt c.gap δ+correction c O ν δ)*linearRisk (c.K δ) O T (ν*δ) := by
  have headInside (u : E) (hu : ‖u‖≤c.M) : WithLp.toLp 2 (u,(0:F))∈c.K δ := by
    have hn : ‖WithLp.toLp 2 (u,δ • (0:F))‖≤c.M := by
      apply (sq_le_sq₀ (norm_nonneg _) c.amplitude_pos.le).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]; simpa using (sq_le_sq₀ (norm_nonneg _) c.amplitude_pos.le).mpr hu
    simpa using (c.graph δ hδ hg u 0 hn).1 (zero_direction c u)
  have hn : (c.K δ).Nonempty := ⟨_,headInside 0 (by simpa using c.amplitude_pos.le)⟩
  let r := linearRisk (c.K δ) O T (ν*δ)
  obtain ⟨D,hr⟩ := linearRisk_attained (O:=O) (T:=T) (c.compact δ) hn (mul_nonneg hν hδ.le)
  have h0 : 0≤r := hr.1
  let A := D.comp (headMap O)-headMap T
  have nom : ‖A‖≤r/c.M := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg h0 c.amplitude_pos.le)
    intro x hx
    have hu : ‖c.M • x‖≤c.M := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos c.amplitude_pos,hx,mul_one]
    have he := hr.2 _ (headInside _ hu) 0 (by simpa using mul_nonneg hν hδ.le)
    rw [add_zero] at he
    change ‖D (headMap O (c.M • x))-headMap T (c.M • x)‖≤r at he
    rw [map_smul,map_smul,map_smul,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos c.amplitude_pos] at he
    exact (le_div_iff₀ c.amplitude_pos).mpr (by change _*c.M≤r; rwa [mul_comm])
  have cp : 0≤correction c O ν δ := by dsimp [correction]; positivity [c.gap_pos,c.amplitude_pos]
  let k := tilt c.gap δ+correction c O ν δ
  have kpos : 0≤k := add_nonneg ((zero_le_one.trans (tilt_one_le _ _))) cp
  have coef : linearCoefficient c O T ν≤k*r/δ := by
    apply csInf_le (show BddBelow {q | ∃ J : N →L[ℝ] G, bounds (effectiveBody c ν) (projected O) (centered O T) 0 J q}
      from ⟨0,fun _ ⟨_,h⟩ => h.1⟩)
    refine ⟨D,div_nonneg (mul_nonneg kpos h0) hδ.le,?_⟩
    intro w hw noise hnoise
    have hz : noise=0 := norm_eq_zero.mp (hnoise.antisymm (norm_nonneg _))
    subst noise; rw [add_zero]
    let y := disturbance O w
    let p := Ellipsoid.pinv (headMap O) y
    have decomp : D (projected O w)-centered O T w=
        (D y-tailMap T w.fst)-A p := by
      change D (y-projector O y)-(tailMap T w.fst-headMap T p)=
        _-(D (headMap O p)-headMap T p)
      have h : headMap O p=projector O y := Ellipsoid.apply_pinv _ _
      rw [map_sub,h]; abel
    have dy : ‖y‖≤‖tailMap O‖*(c.M/c.gap)+ν :=
      (norm_add_le _ _).trans (add_le_add (((tailMap O).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (tail_norm c hw.1) (norm_nonneg _))) hw.2)
    have corr : δ*‖A p‖≤correction c O ν δ*r := by
      have pp := (Ellipsoid.pinv (headMap O)).le_opNorm y
      have c1 := (A.le_opNorm p).trans (mul_le_mul nom
        (pp.trans (mul_le_mul_of_nonneg_left dy (norm_nonneg _))) (norm_nonneg _) (div_nonneg h0 c.amplitude_pos.le))
      calc δ*‖A p‖ ≤ δ*((r/c.M)*(‖Ellipsoid.pinv (headMap O)‖*(‖tailMap O‖*(c.M/c.gap)+ν))) :=
             mul_le_mul_of_nonneg_left c1 hδ.le
           _ = _ := by dsimp [correction]; field_simp [c.amplitude_pos.ne',c.gap_pos.ne']
    have tr := mul_le_mul_of_nonneg_left (norm_sub_le (D y-tailMap T w.fst) (A p)) hδ.le
    have signed := signed_data_bound c O T hδ hg D hr w hw
    change δ*‖D y-tailMap T w.fst‖≤tilt c.gap δ*r at signed
    rw [decomp]; apply (le_div_iff₀ hδ).mpr; dsimp [k]
    nlinarith only [tr,corr,signed]
  have := (le_div_iff₀ hδ).mp coef; rwa [mul_comm δ]

theorem linear_limit (hdet : (headMap O).toLinearMap.ker ≤ (headMap T).toLinearMap.ker)
    {ν : ℝ} (hν : 0≤ν) :
    Tendsto (fun δ => linearRisk (c.K δ) O T (ν*δ)/δ) (𝓝[>] 0) (𝓝 (linearCoefficient c O T ν)) := by
  let l := linearCoefficient c O T ν
  have fac : ContinuousAt (fun δ => factor δ c.gap) 0 := by
    unfold factor; fun_prop (disch := positivity [c.gap_pos])
  have den : ContinuousAt (fun δ => tilt c.gap δ+correction c O ν δ) 0 := by
    unfold tilt correction; fun_prop
  have den0 : tilt c.gap 0 + correction c O ν 0=1 := by simp [tilt,correction]
  have fac0 : factor 0 c.gap=1 := by norm_num [factor]
  have lo : Tendsto (fun δ => l/(tilt c.gap δ+correction c O ν δ)) (𝓝[>] 0) (𝓝 l) := by
    have h := (continuousAt_const (y:=l)).div den (den0 ▸ one_ne_zero)
    change ContinuousAt (fun δ => l/(tilt c.gap δ+correction c O ν δ)) 0 at h
    have t := h.continuousWithinAt.tendsto (s:=Ioi 0)
    change Tendsto _ _ (𝓝 (l/(tilt c.gap 0+correction c O ν 0))) at t
    rwa [den0,div_one] at t
  have hi : Tendsto (fun δ => factor δ c.gap*l) (𝓝[>] 0) (𝓝 l) := by
    have h := fac.mul (continuousAt_const (y:=l))
    change ContinuousAt (fun δ => factor δ c.gap*l) 0 at h
    have t := h.continuousWithinAt.tendsto (s:=Ioi 0)
    change Tendsto _ _ (𝓝 (factor 0 c.gap*l)) at t
    rwa [fac0,one_mul] at t
  have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ ∧ 2*δ<c.gap := by
    filter_upwards [Ioo_mem_nhdsGT (show 0<c.gap/2 by linarith [c.gap_pos])] with δ h
    exact ⟨h.1,by linarith [h.2]⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [ev] with δ ⟨hd,hg⟩
    have h := finite_linear_lower c O T hν hd hg
    have hp : 0<tilt c.gap δ+correction c O ν δ := by
      have ht := tilt_one_le c.gap δ
      have hc : 0≤correction c O ν δ := by dsimp [correction]; positivity [c.gap_pos,c.amplitude_pos]
      linarith
    apply (div_le_div_iff₀ hp hd).mpr; simpa [l,mul_comm] using h
  · filter_upwards [ev] with δ ⟨hd,hg⟩
    apply (div_le_iff₀ hd).mpr
    simpa [l,mul_comm,mul_left_comm,mul_assoc] using finite_linear_upper c O T hdet hν hd hg

end Paper.FixedExperiment
