import Paper.FixedPlaneGeometry
import ScalarPrice

/-! The noiseless fixed planar experiment with O(x,y)=x+y, T(x,y)=y. -/
noncomputable section
namespace Paper.FixedPlane
open Set ScalarPrice
open scoped RealInnerProductSpace
theorem planar_risks {δ : ℝ} (hp : 0<δ) (hg : 2*δ<1) :
    let c := cosine δ
    let d := sine δ
    ScalarPrice.risk (K δ) O T 0=c*d/(c+d) ∧ ScalarPrice.linearRisk (K δ) O T 0=d ∧
      ScalarPrice.linearRisk (K δ) O T 0 / ScalarPrice.risk (K δ) O T 0 =
        1+Real.tan (Real.arcsin (2*δ)/2) := by
  let c := cosine δ
  let d := sine δ
  obtain ⟨d0,dc,sq,prod⟩ := TwoLevel.half_angle hp.le hg
  change 0≤d at d0; change d<c at dc; change c^2+d^2=1 at sq; change 1*c*d=δ at prod
  have cp := d0.trans_lt dc
  have dp : 0<d := by
    by_contra! h; have : d=0 := le_antisymm h d0; rw [this,mul_zero] at prod; linarith
  have pos : 0<c+d := by linarith
  obtain ⟨top,bot,ntop⟩ := endpoint hp.le hg (c:=c) (d:=d) rfl rfl
  have hn : (K δ).Nonempty := ⟨_,top⟩
  have compact : IsCompact (K δ) := covarianceClass_compact
  let t := (c-d)/(c+d)
  have tp : 0≤t := div_nonneg (sub_nonneg.mpr dc.le) pos.le
  have tu : t≤1 := (div_le_one pos).mpr (by linarith)
  have tcol : t • vec c d∈K δ := by
    apply covarianceClass_rescale top
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg tp]
    simpa using mul_le_mul tu top.1 (norm_nonneg _) zero_le_one
  have noise : O (t • vec c d)=O (vec c (-d)) := by
    rw [map_smul]; change t*(c+d)=c+(-d); dsimp [t]; field_simp; ring
  let h := (2:ℝ)⁻¹ • (t • vec c d-vec c (-d))
  have hmem : h∈halfDiff (K δ) := ⟨_,tcol,_,bot,rfl⟩
  have oh : O h=0 := by simp [h,map_sub,noise]
  have th : T h=c*d/(c+d) := by
    change (2:ℝ)⁻¹*(t*d-(-d))=_; dsimp [t]; field_simp; ring
  have risk : ScalarPrice.risk (K δ) O T 0=c*d/(c+d) := by
    rw [risk_eq_ambiguity compact hn le_rfl]
    apply IsGreatest.csSup_eq
    refine ⟨⟨h,⟨hmem,by simp [oh]⟩,th⟩,?_⟩
    rintro _ ⟨u,⟨⟨x,xm,y,ym,rfl⟩,norm0⟩,rfl⟩
    have oh0 := norm_le_zero_iff.mp norm0
    rw [map_smul,map_sub] at oh0
    change (2:ℝ)⁻¹*(O x-O y)=0 at oh0
    have same : x 0+x 1=y 0+y 1 := by change 2⁻¹*(x 0+x 1-(y 0+y 1))=0 at oh0; linarith
    have gap := fiber_difference d0 dc sq ((sector_iff hp.le hg x).mp xm) ((sector_iff hp.le hg y).mp ym) same
    change (2:ℝ)⁻¹*(x 1-y 1)≤_
    linarith only [gap,show 2*c*d/(c+d)=2*(c*d/(c+d)) by ring]
  have lin : ScalarPrice.linearRisk (K δ) O T 0=d := by
    rw [linearRisk_eq_ambiguity compact hn (fun _ h => covarianceClass_neg h) le_rfl]
    apply IsGreatest.csSup_eq
    let s := (c-d)/(2*c)
    have sp : 0≤s := div_nonneg (sub_nonneg.mpr dc.le) (by positivity)
    have su : s≤1 := (div_le_one (by positivity)).mpr (by linarith)
    let h := s • vec c d+(1-s) • vec (-c) d
    have hh : h∈convexHull ℝ (K δ) := (convex_convexHull ℝ _) (subset_convexHull _ _ top)
      (subset_convexHull _ _ ntop) sp (sub_nonneg.mpr su) (by ring)
    have oz : O h=0 := by
      dsimp only [h]; rw [map_add,map_smul,map_smul]
      change s*(c+d)+(1-s)*(-c+d)=0; dsimp [s]; field_simp; ring
    have tz : T h=d := by change s*d+(1-s)*d=d; ring
    refine ⟨⟨h,⟨hh,by simp [oz]⟩,tz⟩,?_⟩
    rintro _ ⟨x,⟨xm,_⟩,rfl⟩
    apply convexHull_min (s:=K δ) (t:=T ⁻¹' Iic d) _ ((convex_Iic d).linear_preimage T.toLinearMap) xm
    intro y hy
    have cls := TwoLevel.compatible_states axis (a:=1) (b:=0) (M:=1) (by norm_num) hp.le (by simpa using hg) (0:Fin 2) (by
      rw [axis,finrank_span_singleton (show e₀≠0 by intro eq; have := unit_axis; simp [eq] at this)]; decide)
    change y∈covarianceClass (TwoLevel.nominal axis 1 0) 0 δ 1 at hy; rw [cls] at hy
    have tail : ‖axisᗮ.starProjection y‖≤d*‖y‖ := by simpa [d,sine] using hy.2
    rw [projection_tail] at tail
    exact (le_abs_self _).trans (tail.trans (by simpa using mul_le_mul_of_nonneg_left hy.1 d0))
  refine ⟨risk,lin,?_⟩; rw [risk,lin,Real.tan_eq_sin_div_cos]
  have calc' : d/(c*d/(c+d))=1+d/c := by field_simp
  simpa [d,c,sine,cosine,TwoLevel.sine,TwoLevel.cosine] using calc'
end Paper.FixedPlane
