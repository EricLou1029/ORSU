import Paper.GraphRealization
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The sharp graph-slope and residual estimates of Lemma J.1. -/
noncomputable section
namespace Paper.LocalGraph
open Set Metric PaperGeometry
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def residual (H : E →L[ℝ] E) (L : F →L[ℝ] F) (X : E →L[ℝ] F) :=
  X.comp H-L.comp X

def graphVector (X : E →L[ℝ] F) (v : E) : HilbertPair E F := WithLp.toLp 2 (v,X v)

def factor (δ γ : ℝ) := 2/(1+Real.sqrt (1-4*(δ/γ)^2))

private theorem singular_pair (X : E →L[ℝ] F) (hσ : 0 < ‖X‖) :
    ∃ v : E, ∃ w : F, ‖v‖=1 ∧ ‖w‖=1 ∧ X v=‖X‖ • w ∧ X.adjoint w=‖X‖ • v := by
  rcases subsingleton_or_nontrivial E with h|h
  · have hzero : X=0 := by ext x; simp [Subsingleton.elim x 0]
    simp [hzero] at hσ
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) X.continuous.norm.continuousOn
  have hv' : ‖v‖=1 := by simpa using hv
  have hm' : ‖X v‖=‖X‖ := le_antisymm (by simpa [hv'] using X.le_opNorm v)
    (ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) (fun z hz =>
      isMaxOn_iff.mp hm z (by simpa using hz)))
  let w := ‖X‖⁻¹ • X v
  have hw : ‖w‖=1 := by
    rw [show w=‖X‖⁻¹ • X v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ),
      hm',inv_mul_cancel₀ hσ.ne']
  have hXv : X v=‖X‖ • w := by simp [w,smul_smul,hσ.ne']
  refine ⟨v,w,hv',hw,hXv,?_⟩
  have hinner : ⟪X.adjoint w,v⟫=‖X‖ := by
    rw [X.adjoint_inner_left,hXv,real_inner_smul_right,real_inner_self_eq_norm_sq,hw]; ring
  have hle := X.adjoint.le_opNorm w
  rw [ContinuousLinearMap.adjoint.norm_map,hw,mul_one] at hle
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [norm_sub_sq_real,real_inner_smul_right,hinner,norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ.le,hv',mul_one]
  nlinarith only [(sq_le_sq₀ (norm_nonneg _) hσ.le).mpr hle]

/-- The usual gap bound for the separated Sylvester equation. -/
theorem sylvester_gap (H : E →L[ℝ] E) (L : F →L[ℝ] F) (X : E →L[ℝ] F)
    {a b : ℝ} (hh : ∀ v, a*‖v‖^2 ≤ ⟪H v,v⟫) (hl : ∀ w, ⟪L w,w⟫ ≤ b*‖w‖^2) :
    (a-b)*‖X‖ ≤ ‖residual H L X‖ := by
  by_cases hσ : 0 < ‖X‖
  · obtain ⟨v,w,hv,hw,hvX,hwX⟩ := singular_pair X hσ
    have hinner : ⟪residual H L X v,w⟫=‖X‖*(⟪H v,v⟫-⟪L w,w⟫) := by
      change ⟪X (H v)-L (X v),w⟫=_
      rw [inner_sub_left,← X.adjoint_inner_right,hwX,real_inner_smul_right,hvX,map_smul,real_inner_smul_left]
      ring
    have hvv := hh v
    have hww := hl w
    rw [hv,one_pow,mul_one] at hvv
    rw [hw,one_pow,mul_one] at hww
    have hbound := (real_inner_le_norm (residual H L X v) w).trans
      (mul_le_mul_of_nonneg_right ((residual H L X).le_opNorm v) (norm_nonneg _))
    rw [hv,hw,mul_one,mul_one,hinner] at hbound
    nlinarith only [hbound,mul_nonneg hσ.le (sub_nonneg.mpr hvv),mul_nonneg hσ.le (sub_nonneg.mpr hww)]
  · rw [le_antisymm (le_of_not_gt hσ) (norm_nonneg _),mul_zero]
    exact norm_nonneg _

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem invariant_residual_bound (H : E →L[ℝ] E) (L : F →L[ℝ] F) (X : E →L[ℝ] F)
    (C : HilbertPair E F →L[ℝ] HilbertPair E F)
    (hinv : ∀ v, (C (graphVector X v)).snd=X (C (graphVector X v)).fst) :
    ‖residual H L X‖ ≤ (1+‖X‖^2)*‖C-blockDiagonal H L‖ := by
  let D := C-blockDiagonal H L
  let k := Real.sqrt (1+‖X‖^2)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have he : k^2=1+‖X‖^2 := Real.sq_sqrt (by positivity)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let g := graphVector X v
  let d := D g
  have hid : residual H L X v = d.snd-X d.fst := by
    change X (H v)-L (X v) = ((C g).snd-L (X v))-X ((C g).fst-H v)
    rw [map_sub,show (C g).snd=X (C g).fst from hinv v]
    abel
  have h1 : ‖g‖ ≤ k*‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,he]
    change ‖v‖^2+‖X v‖^2 ≤ _
    have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (X.le_opNorm v)
    rw [mul_pow] at h; nlinarith only [h]
  have h2 : ‖d.snd‖+‖X‖*‖d.fst‖ ≤ k*‖d‖ := by
    apply (sq_le_sq₀ (by positivity) (mul_nonneg hk (norm_nonneg _))).mp
    rw [mul_pow,he,WithLp.prod_norm_sq_eq_of_L2]
    nlinarith only [sq_nonneg (‖X‖*‖d.snd‖-‖d.fst‖)]
  rw [hid]
  calc
    _ ≤ ‖d.snd‖+‖X d.fst‖ := norm_sub_le _ _
    _ ≤ ‖d.snd‖+‖X‖*‖d.fst‖ := add_le_add_right (X.le_opNorm _) _
    _ ≤ k*‖d‖ := h2
    _ ≤ k*(‖D‖*(k*‖v‖)) := mul_le_mul_of_nonneg_left
      ((D.le_opNorm g).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) hk
    _ = _ := by change _=(1+‖X‖^2)*‖D‖*‖v‖; rw [← he]; ring

private theorem plane_identity {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (C : D →L[ℝ] D) (hC : C.IsSymmetric) (v w : D) (s : ℝ)
    (hcross : ⟪C (v+s • w),w-s • v⟫=0) :
    (1-s^2)*(⟪C (v+s • w),v+s • w⟫-⟪C (w-s • v),w-s • v⟫) =
      (1+s^2)^2*(⟪C v,v⟫-⟪C w,w⟫) := by
  have hs : ⟪C w,v⟫=⟪C v,w⟫ := (hC w v).trans (real_inner_comm _ _)
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,hs] at hcross ⊢
  linear_combination 4*s*hcross

/-- A separated spectral graph that lies on the leading side of the
perturbed split must select the smaller graph-angle root. -/
theorem graph_norm_lt_one (X : E →L[ℝ] F) (C : HilbertPair E F →L[ℝ] HilbertPair E F)
    (hC : C.IsSymmetric) (hinv : ∀ v, (C (graphVector X v)).snd=X (C (graphVector X v)).fst)
    (hhead : ∀ (v : E) (w : F), ‖v‖=1 → ‖w‖=1 →
      ⟪C (WithLp.toLp 2 ((0:E),w)),WithLp.toLp 2 (0,w)⟫ <
        ⟪C (WithLp.toLp 2 (v,(0:F))),WithLp.toLp 2 (v,0)⟫)
    {a b : ℝ} (hgap : b<a)
    (hlab : ∀ v, a*‖graphVector X v‖^2 ≤ ⟪C (graphVector X v),graphVector X v⟫)
    (hupp : ∀ z, (∀ v, ⟪z,graphVector X v⟫=0) → ⟪C z,z⟫ ≤ b*‖z‖^2) : ‖X‖ < 1 := by
  by_cases hσ : 0 < ‖X‖
  · obtain ⟨v,w,hv,hw,hvX,hwX⟩ := singular_pair X hσ
    let s := ‖X‖
    let p := WithLp.toLp 2 (v,(0:F))
    let q := WithLp.toLp 2 ((0:E),w)
    let g := p+s • q
    let z := q-s • p
    have hgeo : g=graphVector X v := by
      apply WithLp.ofLp_injective 2
      change (v+s • (0:E),0+s • w)=(v,X v)
      simp [hvX,s]
    have hz (t : E) : ⟪z,graphVector X t⟫=0 := by
      change ⟪0-s • v,t⟫ + ⟪w-s • (0:F),X t⟫=0
      rw [smul_zero,sub_zero,zero_sub,inner_neg_left,real_inner_smul_left,← X.adjoint_inner_left,hwX,
        real_inner_smul_left]; dsimp [s]; ring
    have hgNorm : ‖g‖^2=1+s^2 := by
      rw [hgeo,WithLp.prod_norm_sq_eq_of_L2]
      change ‖v‖^2+‖X v‖^2=_
      rw [hvX,norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ.le,hw,hv]; ring
    have hzNorm : ‖z‖^2=1+s^2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖0-s • v‖^2+‖w-s • (0:F)‖^2=_
      rw [zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ.le,smul_zero,sub_zero,hw,hv]
      ring
    have hin : C g=graphVector X (C g).fst := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl (by rw [hgeo]; exact hinv v)
    have hcross : ⟪C g,z⟫=0 := by
      calc ⟪C g,z⟫ = ⟪z,C g⟫ := real_inner_comm _ _
           _ = ⟪z,graphVector X (C g).fst⟫ := congrArg (fun y => ⟪z,y⟫) hin
           _ = 0 := hz _
    have idn := plane_identity C hC p q s hcross
    change (1-s^2)*(⟪C g,g⟫-⟪C z,z⟫)=(1+s^2)^2*(⟪C p,p⟫-⟪C q,q⟫) at idn
    have hpos : 0 < (1+s^2)^2*(⟪C p,p⟫-⟪C q,q⟫) :=
      mul_pos (by positivity) (sub_pos.mpr (hhead v w hv hw))
    have hg' := hlab v
    rw [← hgeo,hgNorm] at hg'
    have hz' := hupp z hz
    rw [hzNorm] at hz'
    have hr : 0 < ⟪C g,g⟫-⟪C z,z⟫ := by
      nlinarith only [hg',hz',mul_pos (sub_pos.mpr hgap) (show 0<1+s^2 by positivity)]
    have hs1 := pos_of_mul_pos_left (idn.symm ▸ hpos) hr.le
    change s<1
    nlinarith [sq_nonneg (s-1)]
  · linarith

theorem slope_squared {δ γ s : ℝ} (hδ : 0 < δ) (hγ : 2*δ<γ) (hs : 0 ≤ s)
    (hsmall : s<1) (hbound : γ*s ≤ (1+s^2)*δ) : s^2 ≤ factor δ γ-1 := by
  have hp : 0 < γ := by linarith
  let t := δ/γ
  have ht : 0 < t := div_pos hδ hp
  have hhalf : t < 1/2 := (div_lt_iff₀ hp).mpr (by linarith)
  have hrad : 0 ≤ 1-4*t^2 := by nlinarith [mul_pos (sub_pos.mpr hhalf) (show 0<1/2+t by positivity)]
  let r := Real.sqrt (1-4*t^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=1-4*t^2 := Real.sq_sqrt hrad
  have hs' : s ≤ (1+s^2)*t := by
    change s ≤ (1+s^2)*(δ/γ)
    rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith only [hbound]
  have hsq := (sq_le_sq₀ hs (by positivity)).mpr hs'
  have hlin : r*(1+s^2) ≤ 1-s^2 := by
    have hn : 0 ≤ 1-s^2 := by nlinarith [sq_le_sq₀ hs zero_le_one |>.mpr hsmall.le]
    apply (sq_le_sq₀ (by positivity) hn).mp
    rw [mul_pow,hr2]
    nlinarith only [hsq]
  change s^2 ≤ 2/(1+r)-1
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < 1+r)]
  linarith only [hlin]

end Paper.LocalGraph
