import Paper.JointMomentScaling

/-! The probability estimate for the joint moment decoder in the nominal eigenframe. -/
noncomputable section
namespace Paper.JointMoment
open Set Real ScalarPrice GaussianClip Moment ExactLifts SpectralRecovery MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Pointwise
variable {n r s : ℕ}

private theorem clip_scale {c:ℝ} (hc : 0≤c) (b x : ℝ) : clip (c*b) (c*x)=c*clip b x := by
  simp [clip,mul_max_of_nonneg _ _ hc,mul_min_of_nonneg _ _ hc]

theorem threshold_residual {q : ℝ} (hq : 1≤q) :
    let b := jointThreshold q
    0<b ∧ 9*(exp (-b^2/2)+4^4*K₀*spectralFactor q*exp (-b^2/4))≤1 := by
  let z := 9*(1+4^4*K₀*spectralFactor q)
  have lh : 0≤log (π*(q+3)) := Real.log_nonneg (by nlinarith [pi_gt_three,mul_nonneg pi_pos.le (sub_nonneg.mpr hq)])
  have as : 1≤spectralFactor q := by dsimp [spectralFactor]; linarith
  have kn := zero_le_one.trans one_le_K₀
  have z1 : 1<z := by dsimp [z]; nlinarith [mul_nonneg kn (zero_le_one.trans as)]
  have zp : 0<z := zero_lt_one.trans z1
  let b := jointThreshold q
  have bp : 0<b := by change 0<2*√(log z); positivity [Real.log_pos z1]
  have e : exp (-b^2/4)=z⁻¹ := by
    change exp (-(2*√(log z))^2/4)=_
    rw [mul_pow,sq_sqrt (Real.log_pos z1).le,show -(2^2*log z)/4= -log z by ring,Real.exp_neg,Real.exp_log zp]
  have e' : exp (-b^2/2)≤exp (-b^2/4) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg b])
  refine ⟨bp,?_⟩
  change 9*(exp (-b^2/2)+4^4*K₀*spectralFactor q*exp (-b^2/4))≤1
  rw [e] at e' ⊢
  have h := inv_mul_cancel₀ zp.ne'
  change z⁻¹*(9*(1+4^4*K₀*spectralFactor q))=1 at h; nlinarith only [h,e']

theorem joint_gaussian (C : Set (Space n)) (cc : Convex ℝ C) (c0 : C∈nhds 0)
    (solid : ∀ x∈C, ∀ y : Space n, (∀ i, |y i|≤|x i|) → y∈C)
    (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (f : Fin s → Fin n) (d : Fin s → ℝ)
    (hd : ∀ j, 0≤d j) (J : Space n →L[ℝ] Space s) (coord : ∀ x j, (J x) j=d j*x (f j))
    {M : ℝ} (hM : 0<M)
    (outer : C ⊆ {x : Space n | ‖x‖≤M ∧ J x∈schurPrior (Threshold.cauchy g a)})
    (inner : {x : Space n | ‖x‖≤M ∧ J x∈schurPrior (Threshold.cauchy g a)} ⊆ (3:ℝ) • C)
    (μ : Measure (Space n)) [IsGaussian μ] (hm : ∫ x,x ∂μ=0) (hs : marginalStd μ∈C) :
    (∫ x, (gauge C x)^2 ∂μ) ≤ (1+jointThreshold ‖Threshold.schurMultiplier (Threshold.cauchy g a)‖)^2 := by
  let B := Threshold.cauchy g a
  let q := ‖Threshold.schurMultiplier B‖
  let b := jointThreshold q
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lower,_,_⟩ := Threshold.threshold_structure g a hg ha j₀ i₀ hz
  obtain ⟨bp,opt⟩ := threshold_residual ((le_max_left ..).trans lower)
  have nn : 0<b := bp
  let X := fun (i : Fin n) (x : Space n) => x i
  let v := variances μ
  let R := fun x => WithLp.toLp 2 (remainder X v b x)
  let L := fun x => WithLp.toLp 2 (clipped X v b x)
  have hX := centered_coordinate_law μ hm
  let Y := fun (j : Fin s) (x : Space n) => d j*x (f j)
  let w : Fin s → NNReal := fun j => NNReal.mk ((d j)^2) (sq_nonneg _)*v (f j)
  have law (j) : HasLaw (Y j) (gaussianReal 0 (w j)) μ := by
    simpa [Y,w,v] using gaussianReal_const_mul (hX (f j)) (d j)
  have std (j) : stdev w j = d j*stdev v (f j) := by
    change √((d j)^2*(v (f j):ℝ))=_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hd j)]; rfl
  have eqst : (J (marginalStd μ)).ofLp=stdev w := by funext j; rw [std,coord]; rfl
  have comm (x) : (J (R x)).ofLp=remainder Y w b x := by
    funext j
    change (J (R x)) j = Y j x-clip (b*stdev w j) (Y j x)
    rw [coord,std,show b*(d j*stdev v (f j))=d j*(b*stdev v (f j)) by ring]
    change d j*(X (f j) x-clip (b*stdev v (f j)) (X (f j) x))=d j*(X (f j) x)-clip (d j*(b*stdev v (f j))) (d j*(X (f j) x))
    rw [clip_scale (hd j)]; ring
  have normB := (outer hs).1
  have memB : stdev w∈schurBody B := eqst ▸ (outer hs).2
  obtain ⟨ir,er⟩ := euclidean_remainder X v hX nn.le
  obtain ⟨ig,eg⟩ := cauchy_remainder g a hg ha j₀ i₀ hz Y w law nn.le memB
  have ones (j) : B j i₀=1 := by simp [B,Threshold.cauchy,hz,(hg j).ne']
  obtain ⟨cp,cv,sy,ne,_⟩ := schurPrior_geometry B i₀ ones
  have pt (x) : (gauge C (R x))^2 ≤ 9*(‖R x‖^2/M^2+(gauge (schurBody B) (remainder Y w b x))^2) := by
    simpa only [schurPrior_gauge,comm] using joint_gauge_le cv cp.isClosed (prior_nhds cv sy ne) J hM inner (R x)
  have contR : Continuous R := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    apply continuous_pi; intro i
    change Continuous (fun x : Space n => x i - clip (b*√(v i)) (x i))
    unfold clip; fun_prop
  have cm := (continuous_gauge cc c0).comp contR
  have ism := (((ir.div_const (M^2)).add ig).const_mul 9)
  have iG : Integrable (fun x => (gauge C (R x))^2) μ := ism.mono' (cm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using pt x)
  have int := integral_mono iG ism pt
  change (∫ x,(gauge C (R x))^2 ∂μ) ≤ ∫ x, 9*(‖R x‖^2/M^2+(gauge (schurBody B) (remainder Y w b x))^2) ∂μ at int
  rw [integral_const_mul,integral_add (ir.div_const _) ig,integral_div] at int
  have sumv : (∑ i, (v i:ℝ))≤M^2 := by
    have q' := (sq_le_sq₀ (norm_nonneg _) hM.le).mpr normB
    rw [EuclideanSpace.real_norm_sq_eq] at q'
    change (∑ i,∫ x : Space n,(x i)^2 ∂μ)≤M^2
    simpa [marginalStd,Real.sq_sqrt (integral_nonneg fun x : Space n => sq_nonneg (x _))] using q'
  have eu : (∫ x, ‖R x‖^2 ∂μ)/M^2 ≤ exp (-b^2/2) :=
    (div_le_iff₀ (sq_pos_of_pos hM)).mpr (er.trans (mul_le_mul_of_nonneg_left sumv (exp_pos _).le))
  have boundR : (∫ x,(gauge C (R x))^2 ∂μ) ≤ 1 := int.trans ((by gcongr : 9*((∫ x, ‖R x‖^2 ∂μ)/M^2 + (∫ x,(gauge (schurBody B) (remainder Y w b x))^2 ∂μ)) ≤ 9*(exp (-b^2/2)+4^4*K₀*spectralFactor q*exp (-b^2/4))).trans opt)
  have memR := (memLp_two_iff_integrable_sq cm.aestronglyMeasurable).mpr iG
  have bdR : lpNorm (fun x => gauge C (R x)) 2 μ ≤ 1 := by
    change lpNorm (gauge C ∘ R) 2 μ ≤ 1
    rw [lpNorm_two cm.aestronglyMeasurable]; exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using boundR⟩
  have clipped (x : Space n) : gauge C (L x)≤b := by
    apply gauge_le_of_mem nn.le
    apply (mem_smul_set_iff_inv_smul_mem₀ nn.ne' _ _).mpr
    apply solid _ hs
    intro i
    change |b⁻¹*clip (b*stdev v i) (x i)| ≤ |stdev v i|
    have si : 0≤stdev v i := sqrt_nonneg (v i:ℝ)
    rw [abs_mul,abs_of_pos (inv_pos.mpr nn),←div_eq_inv_mul,div_le_iff₀ nn,abs_of_nonneg (show 0≤stdev v i from si),mul_comm]
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (by nlinarith [mul_nonneg nn.le si]) (min_le_left _ _)⟩
  have bd (x : Space n) : ‖gauge C x‖ ≤ b+gauge C (R x) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (gauge_nonneg _)]
    have ee : x=L x+R x := by ext i; change x i = clip (b*stdev v i) (x i)+(x i-clip (b*stdev v i) (x i)); ring
    calc gauge C x = gauge C (L x+R x) := congrArg (gauge C) ee
         _ ≤ _ := gauge_add_le cc (absorbent_nhds_zero c0) (L x) (R x)
         _ ≤ _ := add_le_add_left (clipped x) _
  have mc : MemLp (fun _ : Space n => b) 2 μ := memLp_const _
  have mcR := mc.add memR
  have pre := (lpNorm_mono_real mcR bd).trans (lpNorm_add_le mc (by norm_num))
  have bc : lpNorm (fun _ : Space n => b) 2 μ=b := by rw [lpNorm_const (by norm_num) (NeZero.ne μ),Real.norm_eq_abs,abs_of_pos nn]; simp
  rw [bc,lpNorm_two (continuous_gauge cc c0).aestronglyMeasurable] at pre
  change lpNorm (gauge C ∘ R) 2 μ≤1 at bdR
  have up : √(∫ x,(gauge C x)^2 ∂μ)≤1+b := by linarith
  exact (Real.sqrt_le_iff.mp up).2
end Paper.JointMoment
