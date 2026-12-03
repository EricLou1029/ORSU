import Paper.RankOneCone
import Paper.TwoLevelAngles

/-! Appendix K. Orthogonal projection of the original state class onto the
plane of the simple top and any minimum-gap eigenvector. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom (n+1)}
variable {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}

private theorem eigen_inner_zero (hA : A.IsPositive) {e w : Space (n+1)} {s t : ℝ}
    (he : A e = s • e) (hw : A w = t • w) (hne : s ≠ t) : ⟪e,w⟫ = 0 := by
  have h := hA.inner_left_eq_inner_right e w
  rw [he,hw,real_inner_smul_left,real_inner_smul_right] at h
  exact (mul_eq_zero.mp (show (s-t)*⟪e,w⟫=0 by linarith)).resolve_left (sub_ne_zero.mpr hne)

/-- Rotate inside the minimum-gap eigenspace while keeping the top vector fixed. -/
private theorem frame_with_min_direction (hA : A.IsPositive) (hf : OrderedFrame A v a)
    {g : ℝ} (hg : 0<g) {w : Space (n+1)} (hw : ‖w‖=1) (ew : A w=(a 0-g) • w) :
    ∃ (f : Fin (n+1) → Space (n+1)) (j : Fin (n+1)), OrderedFrame A f a ∧
      f 0=v 0 ∧ j≠0 ∧ f j=w ∧ a 0-a j=g := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, ⟪v j,w⟫≠0 := by
    by_contra! h
    have hp := frame_parseval hf.1 w
    simp [h,hw] at hp
  have ej : a j=a 0-g := by
    by_contra ne
    exact hj (eigen_inner_zero hA (hf.2.2 j) ew ne)
  have j0 : j≠0 := by rintro rfl; linarith
  let u := v j-w
  let R := (Submodule.span ℝ ({u} : Set (Space (n+1)))).orthogonal.reflection
  have send : R (v j)=w := Submodule.reflection_sub ((hf.1.norm_eq_one j).trans hw.symm)
  have eu : A u=(a 0-g) • u := by simp [u,hf.2.2,ej,ew,smul_sub]
  have form (y : Space (n+1)) : R y = -(2 • (⟪u,y⟫/‖u‖^2) • u-y) := by
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]; simp
  have comm (y : Space (n+1)) : A (R y)=R (A y) := by
    rw [form,form,map_neg,map_sub,map_nsmul,map_smul,eu,←hA.inner_left_eq_inner_right,
      eu,real_inner_smul_left]
    module
  have fix0 : R (v 0)=v 0 := by
    rw [form,eigen_inner_zero hA eu (hf.2.2 0) (by linarith)]
    simp
  refine ⟨fun i => R (v i),j,⟨R.toLinearIsometry.orthonormal_comp_iff.mpr hf.1,hf.2.1,?_⟩,
    fix0,j0,send,by linarith⟩
  intro i; rw [comm,hf.2.2,map_smul]

private theorem simple_top_line (hA : A.IsPositive) (hf : OrderedFrame A v a)
    {g : ℝ} (hg : 0<g) (gap : ∀ i ≠ 0, g≤a 0-a i) :
    Module.End.eigenspace A.toLinearMap (a 0)=Submodule.span ℝ {v 0} := by
  apply le_antisymm
  · intro x hx
    have ex : A x = a 0 • x := Module.End.mem_eigenspace_iff.mp hx
    have dec : ∑ i, ⟪v i,x⟫ • v i=x := by simpa using (frameBasis hf.1).sum_repr' x
    rw [Finset.sum_eq_single 0 (fun i _ hi => by
      rw [eigen_inner_zero hA (hf.2.2 i) ex (by linarith [gap i hi]),zero_smul]) (by simp)] at dec
    exact Submodule.mem_span_singleton.mpr ⟨_,dec⟩
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _=v 0)
    exact Module.End.mem_eigenspace_iff.mpr (hf.2.2 0)

private theorem tail_planar (hf : OrderedFrame A v a) {j : Fin (n+1)} (hj : a j≠a 0)
    (b t : ℝ) (i : Fin (n+1)) :
    tailCoords v a (b • v 0+t • v j) i = if i=j then t else 0 := by
  by_cases e : a i=a 0
  · have ne : i≠j := by rintro rfl; exact hj e
    simp [tailCoords,e,ne]
  · have ne : i≠0 := by rintro rfl; exact e rfl
    simp [tailCoords,e,ne,inner_add_right,real_inner_smul_right,orthonormal_iff_ite.mp hf.1]

private theorem planar_unit_mem (hA : A.IsPositive) (hf : OrderedFrame A v a)
    {g δ c d : ℝ} (hδ : 0<δ) (hg : 2*δ<g) (gap : ∀ i ≠ 0, g≤a 0-a i)
    (hd : 0<d) (dc : d<c) (cd : c^2+d^2=1) (prod : g*c*d=δ)
    {j : Fin (n+1)} (j0 : j≠0) (gj : a 0-a j=g) {b t : ℝ}
    (hu : ‖b • v 0+t • v j‖=1) (slope : c*|t|≤d*|b|) :
    b • v 0+t • v j ∈ covarianceClass A 0 δ 1 := by
  have orth : ⟪v 0,v j⟫=0 := (orthonormal_iff_ite.mp hf.1 _ _).trans (if_neg j0.symm)
  have len := congrArg (fun z : ℝ => z^2) hu
  simp only [norm_add_sq_real,real_inner_smul_right,real_inner_smul_left,orth,mul_zero,add_zero,
    norm_smul,Real.norm_eq_abs,hf.1.norm_eq_one,mul_one,sq_abs,one_pow] at len
  have sq := pow_le_pow_left₀ (mul_nonneg (hd.trans dc).le (abs_nonneg _)) slope 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at sq
  have td : t^2≤d^2 := by
    nlinarith only [sq,congrArg (fun z : ℝ => z*t^2) cd,
      congrArg (fun z : ℝ => z*d^2) len]
  have cases (i : Fin (n+1)) : a i=a 0 ∨ g≤a 0-a i := by
    by_cases hi : i=0
    · exact Or.inl (congrArg a hi)
    · exact Or.inr (gap i hi)
  have ne : a j≠a 0 := by intro h; linarith
  have endpt := rankOne_cap_endpoint hA hf hδ hg gap hd dc cd prod j0 gj
    (M:=1) one_pos (s:=c) rfl
  rw [one_smul] at endpt
  have unitEnd : ‖c • v 0+d • v j‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [norm_add_sq_real,real_inner_smul_right,real_inner_smul_left,orth,norm_smul,
      Real.norm_eq_abs,hf.1.norm_eq_one] using cd
  obtain ⟨p,hp,q,hq,total,budget⟩ := (rankOne_sphere_iff_tail hA hf hδ hg cases unitEnd).mp endpt
  apply (rankOne_sphere_iff_tail hA hf hδ hg cases hu).mpr
  refine ⟨p,hp,q,hq,total,fun i => ?_⟩
  have bound := budget i
  rw [tail_planar hf ne] at bound ⊢
  by_cases hi : i=j
  · simp only [if_pos hi] at bound ⊢
    exact td.trans bound
  · simpa only [if_neg hi] using bound

/-! The inequality in the plane is the double sector of half-angle θ:
in its two orthonormal coordinates it reads cos θ |t| ≤ sin θ |b|. -/
/-- Exact orthogonal image on the simple top eigenspace plus any unit
minimum-gap direction. The closed cone contains both signs and its boundary. -/
theorem rankOne_plane_projection_eq (hA : A.IsPositive) (hf : OrderedFrame A v a)
    {δ g M : ℝ} (hδ : 0<δ) (hg : 2*δ<g) (gap : ∀ i ≠ 0, g≤a 0-a i)
    (hM : 0≤M) (w : Space (n+1)) (hw : ‖w‖=1) (ew : A w=(a 0-g) • w) :
    let V := Module.End.eigenspace A.toLinearMap (a 0)
    let P := V ⊔ Submodule.span ℝ {w}
    P.starProjection '' covarianceClass A 0 δ M =
      {y | y∈P ∧ ‖y‖≤M ∧ TwoLevel.cosine δ g * |⟪w,y⟫| ≤ TwoLevel.sine δ g * |⟪v 0,y⟫|} := by
  intro V P
  let c := TwoLevel.cosine δ g
  let d := TwoLevel.sine δ g
  obtain ⟨hd,dc,cd,prod⟩ := TwoLevel.half_angle hδ.le hg
  change g*c*d=δ at prod
  have dp : 0<d := lt_of_le_of_ne hd (by rintro eq; rw [←eq,mul_zero] at prod; linarith)
  obtain ⟨f,j,fr,top,j0,tail,gj⟩ := frame_with_min_direction hA hf (by linarith : 0<g) hw ew
  have L : P=Submodule.span ℝ {f 0,f j} := by
    rw [Submodule.span_insert]; dsimp only [P,V]
    rw [top,tail,simple_top_line hA hf (by linarith : 0<g) gap]
  have headMem : f 0∈P := L ▸ Submodule.subset_span (by simp)
  have tailMem : f j∈P := L ▸ Submodule.subset_span (by simp)
  have keep (q : Space (n+1)) (mem : q∈P) (x : Space (n+1)) : ⟪q,P.starProjection x⟫=⟪q,x⟫ := by
    have eq : ⟪P.starProjection q,x⟫=⟪q,P.starProjection x⟫ := P.starProjection_isSymmetric q x
    rw [P.starProjection_eq_self_iff.mpr mem] at eq
    exact eq.symm
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨P.starProjection_apply_mem _,(P.norm_starProjection_apply_le _).trans hx.1,?_⟩
    rw [keep w (tail ▸ tailMem),keep (v 0) (top ▸ headMem)]
    simpa only [top,tail] using rankOne_cone_bound hA fr hδ hg gap dp dc cd prod j0 hx
  · rintro ⟨yp,size,angle⟩
    refine ⟨y,?_,P.starProjection_eq_self_iff.mpr yp⟩
    by_cases zero : y=0
    · simpa [zero] using zero_mem_covarianceClass (k:=0) hA hδ.le hM
    let u := ‖y‖⁻¹ • y
    have normy := norm_pos_iff.mpr zero
    have unit : ‖u‖=1 := by simp [u,norm_smul,normy.ne']
    have plane : u∈Submodule.span ℝ {f 0,f j} := L ▸ P.smul_mem _ yp
    obtain ⟨b,t,dec⟩ := Submodule.mem_span_pair.mp plane
    have hu : ‖b • f 0+t • f j‖=1 := dec ▸ unit
    have inner0 : ⟪f 0,u⟫=b := by
      rw [←dec,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        orthonormal_iff_ite.mp fr.1,orthonormal_iff_ite.mp fr.1]; simp [j0.symm]
    have innerj : ⟪f j,u⟫=t := by
      rw [←dec,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        orthonormal_iff_ite.mp fr.1,orthonormal_iff_ite.mp fr.1]; simp [j0]
    have slope : c*|t|≤d*|b| := by
      rw [←inner0,←innerj,top,tail]
      simp only [u,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr normy)]
      change c*(‖y‖⁻¹*|⟪w,y⟫|)≤d*(‖y‖⁻¹*|⟪v 0,y⟫|)
      calc _ = ‖y‖⁻¹*(c*|⟪w,y⟫|) := by ring
           _ ≤ ‖y‖⁻¹*(d*|⟪v 0,y⟫|) := mul_le_mul_of_nonneg_left angle (inv_pos.mpr normy).le
           _ = _ := by ring
    have compat := planar_unit_mem hA fr hδ hg gap dp dc cd prod j0 gj hu slope
    rw [dec] at compat
    have recover : ‖y‖ • u=y := by simp [u,smul_smul,normy.ne']
    exact recover ▸ covarianceClass_rescale compat (recover.symm ▸ size)

/-- The same image expressed by the acute (unoriented) angle to the top
line, with the origin included separately as it has no direction. -/
theorem rankOne_plane_angle_projection_eq (hA : A.IsPositive) (hf : OrderedFrame A v a)
    {δ g M : ℝ} (hδ : 0<δ) (hg : 2*δ<g) (gap : ∀ i ≠ 0, g≤a 0-a i)
    (hM : 0≤M) (w : Space (n+1)) (hw : ‖w‖=1) (ew : A w=(a 0-g) • w) :
    let V := Module.End.eigenspace A.toLinearMap (a 0)
    let P := V ⊔ Submodule.span ℝ {w}
    P.starProjection '' covarianceClass A 0 δ M =
      {y | y∈P ∧ ‖y‖≤M ∧ (y=0 ∨
        Real.arccos (|⟪v 0,y⟫| / ‖y‖) ≤ Real.arcsin (2*δ/g)/2)} := by
  intro V P
  rw [rankOne_plane_projection_eq hA hf hδ hg gap hM w hw ew]
  ext y
  simp only [mem_ofPred_eq]
  apply and_congr_right
  intro yp
  change y∈P at yp
  apply and_congr_right
  intro _
  by_cases zero : y=0
  · simp [zero]
  rw [or_iff_right zero]
  let θ := Real.arcsin (2*δ/g)/2
  let c := Real.cos θ
  let d := Real.sin θ
  let U := |⟪v 0,y⟫|
  let Z := |⟪w,y⟫|
  change c*Z≤d*U ↔ Real.arccos (U/‖y‖)≤θ
  obtain ⟨ds,dc,unit,_⟩ := TwoLevel.half_angle hδ.le hg
  change 0≤d at ds
  change d<c at dc
  change c^2+d^2=1 at unit
  have cc := ds.trans dc.le
  have u0 : 0≤U := abs_nonneg _
  have z0 : 0≤Z := abs_nonneg _
  have ny := norm_pos_iff.mpr zero
  have ortho : ⟪v 0,w⟫=0 := eigen_inner_zero hA (hf.2.2 0) ew (by linarith)
  have wo : ⟪w,v 0⟫=0 := (real_inner_comm _ _).trans ortho
  have plane : P=Submodule.span ℝ {v 0,w} := by
    rw [Submodule.span_insert]; dsimp [P,V]
    rw [simple_top_line hA hf (by linarith : 0<g) gap]
  obtain ⟨b,t,dec⟩ := Submodule.mem_span_pair.mp (plane ▸ yp)
  have len : ‖y‖^2=U^2+Z^2 := by
    dsimp only [U,Z]
    rw [←dec]
    simp [norm_add_sq_real,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      ortho,wo,hf.1.norm_eq_one,hw,norm_smul]
  have diff : (c*‖y‖)^2-U^2=(c*Z)^2-(d*U)^2 := by
    linear_combination c^2*len+U^2*unit
  have cone : c*Z≤d*U ↔ c≤U/‖y‖ := by
    rw [le_div_iff₀ ny,←sq_le_sq₀ (mul_nonneg cc z0) (mul_nonneg ds u0),
      ←sq_le_sq₀ (mul_nonneg cc ny.le) u0]
    constructor <;> intro h <;> linarith only [diff,h]
  rw [cone]
  have gp : 0<g := by linarith
  have θ0 : 0≤θ := by
    apply div_nonneg _ (by norm_num)
    exact Real.arcsin_nonneg.mpr (by positivity)
  have θpi : θ≤Real.pi := by
    dsimp only [θ]; linarith [Real.arcsin_le_pi_div_two (2*δ/g),Real.pi_pos]
  constructor
  · intro h
    simpa only [c,Real.arccos_cos θ0 θpi] using Real.arccos_le_arccos h
  · intro h
    have b := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) θpi h
    have upper : U/‖y‖≤1 := (div_le_one ny).mpr (by simpa [U,hf.1.norm_eq_one] using abs_real_inner_le_norm (v 0) y)
    rwa [Real.cos_arccos (by linarith [div_nonneg u0 ny.le]) upper] at b
end Paper
