import Paper.UniformComparison
import Paper.Noise
import Paper.Theorem10_1

/-! The prior certificate, strict observation gain, and the gain ratio in §§3 and 10. -/
noncomputable section
namespace Paper
open Set ScalarPrice Real VectorRisk
open scoped RealInnerProductSpace
variable {n m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

def priorCoefficient (D : Endom n) (B δ M : ℝ) (T : Space n →L[ℝ] Space p) (hb : 0≤B) :=
  let W := recoveryWeight D B δ
  let J := (Ellipsoid.positiveRoot W (recoveryWeight_positive D hb)
    (fun _ hx => recoveryWeight_definite D hb hx)).symm.toContinuousLinearMap
  recoveryRadius B M*‖T.comp J‖

theorem priorCoefficient_eq (D : Endom n) {B δ M : ℝ} (hb : 0≤B) (hm : 0<M) (T : Space n →L[ℝ] Space p) :
    VectorRisk.risk (recoveryEllipsoid D B δ M) (0 : Space n →L[ℝ] Space m) T 0=priorCoefficient D B δ M T hb := by
  rw [recoveryEllipsoid_eq_sublevel D hb]
  have hr : 0<recoveryRadius B M := mul_pos hm (Real.sqrt_pos.mpr (by positivity))
  have z := (Ellipsoid.zero_noise_decoder (recoveryWeight D B δ) (0 : Space n →L[ℝ] Space m) T
    (recoveryWeight_positive D hb) (fun _ hx => recoveryWeight_definite D hb hx) hr).1
  simpa [priorCoefficient] using z

def priorLower (v : Fin n → Space n) (a : Fin n → ℝ) (k : Fin n) (δ M : ℝ) (T : Space n →L[ℝ] Space p) :=
  let B := ellipsoidBeta a k δ
  max (priorCoefficient (spectralDeficit v a k) B δ M T (ellipsoidBeta_pos _ _ _).le/(2+2*B/sqrt 3))
    (M*‖T.comp (plateau v a k δ).starProjection‖)

theorem prior_gain_certificate (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (he : 0≤ε)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let B := ellipsoidBeta a k δ
    let C := 2+2*B/sqrt 3
    let D := spectralDeficit v a k
    let K := covarianceClass A k δ M
    let E := recoveryEllipsoid D B δ M
    let prior := VectorRisk.risk K (0 : Space n →L[ℝ] Space m) T 0
    let R := VectorRisk.risk K O T ε
    let cobs := VectorRisk.risk E O T ε
    let cprior := priorCoefficient D B δ M T (ellipsoidBeta_pos _ _ _).le
    let b := priorLower v a k δ M T
    R≤VectorRisk.linearRisk K O T ε ∧ VectorRisk.linearRisk K O T ε≤prior ∧ prior≤M*‖T‖ ∧
      b≤prior ∧ prior≤cprior ∧ R≤cobs ∧ (cobs<b → R<prior) ∧
      (0<cobs → cprior/(C*cobs)≤prior/R ∧ prior/R≤C*cprior/cobs) := by
  intro B C D K E prior R cobs cprior b
  have ne : K.Nonempty := ⟨0,zero_mem_covarianceClass hA hd.le hm.le⟩
  have maxval := vector_prior (m:=m) covarianceClass_compact ne (fun _ hx => covarianceClass_neg hx) T
  obtain ⟨x,hx,hxval⟩ := maxval.1
  change ‖T x‖=prior at hxval
  have rp : 0≤prior := hxval ▸ norm_nonneg _
  have lin : VectorRisk.linearRisk K O T ε≤prior := csInf_le (show BddBelow
    {r | ∃ L : Space m →L[ℝ] Space p, bounds K O T ε L r} from ⟨0,fun _ ⟨_,h⟩ => h.1⟩)
    ⟨0,rp,fun z hz e _ => by simpa using (maxval.2 ⟨z,hz,rfl⟩)⟩
  have amplitude : prior≤M*‖T‖ := by
    rw [←hxval,mul_comm]
    exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _))
  have ox := uniform_recovery_comparison hA hf k hd hm he O T
  have px := uniform_recovery_comparison hA hf k hd hm (show (0:ℝ)≤0 from le_rfl) (0 : Space n →L[ℝ] Space m) T
  have priorEq : VectorRisk.risk E (0 : Space n →L[ℝ] Space m) T 0=cprior := priorCoefficient_eq D (ellipsoidBeta_pos _ _ _).le hm T
  have hf0 : cprior/C≤prior := by
    have lo := px.2.2.2.1
    change C⁻¹*VectorRisk.risk E (0 : Space n →L[ℝ] Space m) T (C*0)≤prior at lo
    rwa [mul_zero,priorEq,←div_eq_inv_mul] at lo
  have priorLe : prior≤cprior := priorEq ▸ px.2.2.2.2.1
  let F := plateau v a k δ
  have pf : ‖T.comp F.starProjection‖≤prior/M := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg rp hm.le)
    intro z hz
    have sn : ‖F.starProjection z‖≤1 := (F.norm_starProjection_apply_le z).trans_eq hz
    have sz : ‖M • F.starProjection z‖≤M := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm]; simpa using mul_le_mul_of_nonneg_left sn hm.le
    have mem := plateau_ball_subset hA hf k hd.le sz (F.smul_mem M (F.starProjection_apply_mem _))
    have ub := maxval.2 ⟨_,mem,rfl⟩
    change ‖T (M • F.starProjection z)‖≤prior at ub
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hm] at ub
    exact (le_div_iff₀ hm).mpr (by simpa [mul_comm] using ub)
  have lo : b≤prior := max_le hf0 (by simpa [mul_comm] using (le_div_iff₀ hm).mp pf)
  have co : R≤cobs := ox.2.2.2.2.1
  refine ⟨risk_le_linearRisk covarianceClass_compact O T ε,lin,amplitude,lo,priorLe,co,fun less => co.trans_lt (less.trans_le lo),?_⟩
  intro pos
  have bp : 0<B := ellipsoidBeta_pos _ _ _
  have c1 : 1≤C := by change 1≤2+2*B/sqrt 3; linarith [show 0≤2*B/sqrt 3 by positivity]
  have cp := zero_lt_one.trans_le c1
  have ec : IsCompact E := recoveryEllipsoid_compact _ bp.le hm.le
  have mono : cobs ≤ VectorRisk.risk E O T (C*ε) := risk_mono ec (Subset.rfl (s:=E)) O T (by nlinarith)
  have z : cobs/C≤R := by rw [div_eq_inv_mul]; exact (mul_le_mul_of_nonneg_left mono (inv_nonneg.mpr cp.le)).trans ox.2.2.2.1
  have Rpos := (div_pos pos cp).trans_le z
  constructor
  · rw [div_le_div_iff₀ (mul_pos cp pos) Rpos]
    have a := mul_le_mul_of_nonneg_right ((div_le_iff₀ cp).mp hf0) Rpos.le
    have h := mul_le_mul_of_nonneg_left co (mul_nonneg rp cp.le)
    nlinarith only [a,h]
  · rw [div_le_div_iff₀ Rpos pos]
    have a := mul_le_mul_of_nonneg_right priorLe pos.le
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ cp).mp z) (rp.trans priorLe)
    nlinarith only [a,h]

open Moment Target

/-- The strict gain certificate after Corollary 10.3, with the original primal value.
For zero measurement noise the certificate uses the kernel-coordinate decoder. -/
theorem moment_strict_gain {s : ℕ} (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (he : 0≤ε)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) (J : Space n →L[ℝ] Space s)
    {S : Set (Space s)} (hS : IsCompact S) (cv : Convex ℝ S) (sy : ∀ x∈S, -x∈S) (hn : (interior S).Nonempty)
    (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i|≤|x i|) → y∈S) (sqcv : Convex ℝ (coordinateSquares S))
    (env : covarianceClass A k δ M ⊆ {x | ‖x‖≤M ∧ J x∈S}) :
    let K := covarianceClass A k δ M
    let E := recoveryEllipsoid (spectralDeficit v a k) (ellipsoidBeta a k δ) δ M
    let opt := primalOpt J O T (coordinateSquares S) M ε
    min (VectorRisk.risk E O T ε) (sqrt opt)<priorLower v a k δ M T →
      VectorRisk.risk K O T ε < VectorRisk.risk K (0 : Space n →L[ℝ] Space m) T 0 := by
  intro K E opt criterion
  have cert := prior_gain_certificate hA hf k hd hm he O T
  have lePrior := cert.2.2.2.1
  have leEll := cert.2.2.2.2.2.1
  let P := {x : Space n | ‖x‖≤M ∧ J x∈S}
  have prog := theorem_10_1 J O T hS cv sy hn solid sqcv hm he
  have rules : ∃ L : Space m →L[ℝ] Space p, bounds P O T ε L (sqrt opt) := by
    rcases he.eq_or_lt with z|pos
    · obtain ⟨_,minim,all⟩ := prog.2.2.1 z.symm
      obtain ⟨p,hp,pval⟩ := minim.1
      exact ⟨_,all p hp pval⟩
    · obtain ⟨minim,all⟩ := prog.2.1 pos
      obtain ⟨p,hp,pval⟩ := minim.1
      exact ⟨_,all p hp pval⟩
  obtain ⟨L,lh⟩ := rules
  have upper : VectorRisk.risk K O T ε≤sqrt opt := csInf_le (show BddBelow
    {r | ∃ f : Space m → Space p, Measurable f ∧ bounds K O T ε f r} from ⟨0,fun _ ⟨_,_,h⟩ => h.1⟩)
    ⟨L,L.continuous.measurable,lh.1,fun x hx e he' => lh.2 x (env hx) e he'⟩
  exact (le_min leEll upper).trans_lt (criterion.trans_le lePrior)
end Paper
