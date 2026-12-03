import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two-quadratic duality in Appendix A. -/
noncomputable section
namespace Paper.Quadratic
open Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def binary (Q : QuadraticForm ℝ V) (x y : V) (a b : ℝ) : ℝ :=
  a^2*Q x+b^2*Q y+a*b*QuadraticMap.polar Q x y

private theorem binary_eval (Q : QuadraticForm ℝ V) (x y : V) (a b : ℝ) :
    Q (a • x+b • y) = binary Q x y a b := by
  have hp : QuadraticMap.polar Q (a • x) (b • y) = (a*b)*QuadraticMap.polar Q x y := by
    rw [Q.polar_smul_left,Q.polar_smul_right]
    simp [smul_eq_mul,mul_assoc]
  simp only [QuadraticMap.polar,Q.map_smul,smul_eq_mul] at hp
  dsimp [binary,QuadraticMap.polar]
  linarith only [hp]

private theorem scale_to (Q R : QuadraticForm ℝ V) (w : V) (A B c : ℝ) (hc : 0 < c)
    (hQ : Q w = c*A) (hR : R w = c*B) : ∃ z, Q z = A ∧ R z = B := by
  refine ⟨(Real.sqrt c)⁻¹ • w,?_⟩
  simp only [Q.map_smul,R.map_smul,hQ,hR,smul_eq_mul]
  have h := Real.sq_sqrt hc.le
  constructor <;> field_simp [(Real.sqrt_pos.mpr hc).ne'] <;> rw [h]

private theorem realize_sum (Q R : QuadraticForm ℝ V) (x y : V) :
    ∃ z, Q z = Q x+Q y ∧ R z = R x+R y := by
  let A := Q x+Q y
  let B := R x+R y
  change ∃ z, Q z = A ∧ R z = B
  by_cases hzero : A = 0 ∧ B = 0
  · exact ⟨0,by simp [hzero.1],by simp [hzero.2]⟩
  let f (t : ℝ) := binary Q x y (1-t) t * B-binary R x y (1-t) t * A
  have hf : Continuous f := by dsimp [f,binary]; fun_prop
  have h1 : f 1 = -f 0 := by dsimp [f,binary,A,B]; ring
  have hroot : ∃ t ∈ Icc (0:ℝ) 1, f t = 0 := by
    rcases le_total (f 0) 0 with h|h
    · exact intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn ⟨h,by linarith⟩
    · exact intermediate_value_Icc' (zero_le_one' ℝ) hf.continuousOn ⟨by linarith,h⟩
  obtain ⟨t,_,ht⟩ := hroot
  let w := (1-t) • x+t • y
  let v := (-t) • x+(1-t) • y
  have hdet : Q w * B = R w * A := by
    change binary Q x y (1-t) t * B-binary R x y (1-t) t * A = 0 at ht
    simpa only [w,binary_eval] using sub_eq_zero.mp ht
  obtain ⟨c,hc,hd⟩ : ∃ c : ℝ, Q w = c*A ∧ R w = c*B := by
    by_cases hA : A = 0
    · have hB : B ≠ 0 := fun h => hzero ⟨hA,h⟩
      refine ⟨R w / B,?_,by field_simp⟩
      rw [hA,mul_zero] at hdet ⊢
      exact (mul_eq_zero.mp hdet).resolve_right hB
    · refine ⟨Q w/A,by field_simp,?_⟩
      field_simp
      linarith only [hdet]
  by_cases hpos : 0 < c
  · exact scale_to Q R w A B c hpos hc hd
  let k := (1-t)^2+t^2
  have hk : 0 < k := by dsimp [k]; nlinarith [sq_nonneg (2*t-1)]
  have rot (P : QuadraticForm ℝ V) : P w+P v = k*(P x+P y) := by
    dsimp [w,v,k]; rw [binary_eval,binary_eval]; unfold binary; ring
  apply scale_to Q R v A B (k-c) (by linarith)
  · have h : Q w+Q v=k*A := rot Q
    rw [hc] at h
    linarith only [h]
  · have h : R w+R v=k*B := rot R
    rw [hd] at h
    linarith only [h]

/-- Dines' convexity of the joint homogeneous range of two real quadratic forms.
No dimension or regularity hypothesis is required. -/
theorem joint_range_convex (Q R : QuadraticForm ℝ V) :
    Convex ℝ (range fun x => (Q x,R x)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b ha hb _
  obtain ⟨z,hz,hw⟩ := realize_sum Q R (Real.sqrt a • x) (Real.sqrt b • y)
  refine ⟨z,Prod.ext ?_ ?_⟩
  · change Q z = a • Q x+b • Q y
    simpa only [Q.map_smul,← sq,Real.sq_sqrt ha,Real.sq_sqrt hb] using hz
  · change R z = a • R x+b • R y
    simpa only [R.map_smul,← sq,Real.sq_sqrt ha,Real.sq_sqrt hb] using hw

/-- Yuan's two-form alternative, derived by separating the joint range
from the open negative quadrant. -/
theorem yuan (Q R : QuadraticForm ℝ V) (h : ∀ x, 0 ≤ Q x ∨ 0 ≤ R x) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ ∀ x, 0 ≤ a*Q x+b*R x := by
  let U := (Iio (0:ℝ)) ×ˢ (Iio (0:ℝ))
  let J := range fun x => (Q x,R x)
  have hd : Disjoint U J := by
    rw [disjoint_left]
    rintro _ hn ⟨x,rfl⟩
    rcases h x with h'|h'
    · exact h'.not_gt hn.1
    · exact h'.not_gt hn.2
  obtain ⟨f,t,hl,hr⟩ := geometric_hahn_banach_open
    ((convex_Iio (0:ℝ)).prod (convex_Iio (0:ℝ))) (isOpen_Iio.prod isOpen_Iio)
    (joint_range_convex Q R) hd
  have hclosed : closure U ⊆ {z | f z ≤ t} := closure_minimal (fun z hz => (hl z hz).le)
    (isClosed_le f.continuous continuous_const)
  rw [show closure U = Iic (0:ℝ) ×ˢ Iic (0:ℝ) by simp [U,closure_prod_eq]] at hclosed
  have ht := hr (Q 0,R 0) ⟨0,rfl⟩
  have hz := hclosed (show ((0:ℝ),(0:ℝ)) ∈ Iic (0:ℝ) ×ˢ Iic (0:ℝ) by simp)
  change f 0 ≤ t at hz
  simp only [Q.map_zero,R.map_zero] at ht
  change t ≤ f 0 at ht
  rw [map_zero] at ht hz
  have ht0 : t=0 := le_antisymm ht hz
  subst t
  let a := f (1,0)
  let b := f (0,1)
  have he (x y : ℝ) : f (x,y) = x*a+y*b := by
    rw [show (x,y) = x • (1,0) + y • (0,1) by ext <;> simp]
    simp only [map_add,map_smul,smul_eq_mul]
    rfl
  have hnon (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) : x*a+y*b ≤ 0 := by
    rw [← he]
    exact hclosed ⟨hx,hy⟩
  have ha : 0 ≤ a := by simpa using hnon (-1) 0 (by norm_num) le_rfl
  have hb : 0 ≤ b := by simpa using hnon 0 (-1) le_rfl (by norm_num)
  have hs : 0 < a+b := by
    have := hl (-1,-1) ⟨by norm_num,by norm_num⟩
    rw [he] at this
    linarith
  refine ⟨a/(a+b),b/(a+b),div_nonneg ha hs.le,div_nonneg hb hs.le,?_,?_⟩
  · rw [← add_div,div_self hs.ne']
  · intro x
    have hn := hr (Q x,R x) ⟨x,rfl⟩
    rw [he] at hn
    calc
      0 ≤ (Q x*a+R x*b)/(a+b) := div_nonneg hn hs.le
      _ = _ := by ring

/-- Multipliers at strictly positive budgets. -/
private theorem positive_multipliers (Q R D : QuadraticForm ℝ V) {u v m : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hm : 0 ≤ m)
    (hsum : ∀ x : V, x ≠ 0 → 0 < Q x+R x)
    (hbound : ∀ x, Q x ≤ u → R x ≤ v → D x ≤ m) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (∀ x, D x ≤ a*Q x+b*R x) ∧ a*u+b*v=m := by
  let P := (m/u) • Q-D
  let S := (m/v) • R-D
  have h (x : V) : 0 ≤ P x ∨ 0 ≤ S x := by
    by_cases hx : x=0
    · simp [hx]
    let k := max (Q x/u) (R x/v)
    have hq : Q x/u ≤ k := le_max_left _ _
    have hr : R x/v ≤ k := le_max_right _ _
    have hk : 0 < k := by
      by_contra! hbad
      have h1 := (div_le_iff₀ hu).mp (hq.trans hbad)
      have h2 := (div_le_iff₀ hv).mp (hr.trans hbad)
      linarith [hsum x hx]
    let y := (Real.sqrt k)⁻¹ • x
    have hy (A : QuadraticForm ℝ V) : A y = A x/k := by
      dsimp [y]; rw [A.map_smul,smul_eq_mul,← mul_inv,← sq,Real.sq_sqrt hk.le]
      ring
    have ht := hbound y
      (by rw [hy,div_le_iff₀ hk]; linarith only [(div_le_iff₀ hu).mp hq])
      (by rw [hy,div_le_iff₀ hk]; linarith only [(div_le_iff₀ hv).mp hr])
    rw [hy,div_le_iff₀ hk] at ht
    rcases le_total (R x/v) (Q x/u) with hle|hle
    · left; change 0 ≤ (m/u)*Q x-D x
      rw [show k=Q x/u from max_eq_left hle] at ht
      exact sub_nonneg.mpr (ht.trans_eq (by ring))
    · right; change 0 ≤ (m/v)*R x-D x
      rw [show k=R x/v from max_eq_right hle] at ht
      exact sub_nonneg.mpr (ht.trans_eq (by ring))
  obtain ⟨c,d,hc,hd,he,hall⟩ := yuan P S h
  refine ⟨c*(m/u),d*(m/v),by positivity,by positivity,?_,?_⟩
  · intro x
    have h' := hall x
    change 0 ≤ c*((m/u)*Q x-D x)+d*((m/v)*R x-D x) at h'
    linear_combination h' - (D x)*he
  · field_simp
    linear_combination m*he

section Finite
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem feasible_compact (Q R : QuadraticForm ℝ E) (hq : Continuous Q)
    (hr : Continuous R) (hsum : ∀ x : E, x ≠ 0 → 0 < Q x+R x) (u v : ℝ) :
    IsCompact {x | Q x ≤ u ∧ R x ≤ v} := by
  have hcl := (isClosed_le hq (continuous_const (y := u))).inter (isClosed_le hr (continuous_const (y := v)))
  rcases subsingleton_or_nontrivial E with h|h
  · exact (Set.toFinite _).isCompact
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) (hq.add hr).continuousOn
  have hn : ‖w‖=1 := by simpa using hw
  have hp : 0 < Q w+R w := hsum w (by intro h; simp [h] at hn)
  apply (isCompact_closedBall (0:E) (Real.sqrt (max 0 ((u+v)/(Q w+R w))))).of_isClosed_subset hcl
  rintro x ⟨hx,hy⟩
  simp only [Metric.mem_closedBall,dist_zero_right]
  by_cases hx0 : x=0
  · simp [hx0]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let y := (‖x‖⁻¹:ℝ) • x
  have hY : y ∈ Metric.sphere (0:E) 1 := by simpa [y] using norm_smul_inv_norm (𝕜 := ℝ) hx0
  have hh := isMinOn_iff.mp hmin y hY
  change Q w+R w ≤ Q y+R y at hh
  simp only [y,Q.map_smul,R.map_smul,smul_eq_mul,← sq,inv_pow] at hh
  have hco : (Q w+R w)*‖x‖^2 ≤ Q x+R x := by
    calc
      _ ≤ ((‖x‖^2)⁻¹*Q x+(‖x‖^2)⁻¹*R x)*‖x‖^2 := mul_le_mul_of_nonneg_right hh (sq_nonneg _)
      _ = _ := by field_simp
  apply (Real.le_sqrt (norm_nonneg _) (le_max_left _ _)).mpr
  change Q x ≤ u at hx
  change R x ≤ v at hy
  exact ((le_div_iff₀ hp).mpr (by linarith only [hco,hx,hy])).trans (le_max_right _ _)

/-- Costs of all nonnegative quadratic majorants of the target. -/
def dualCosts (Q R D : E → ℝ) (u v : ℝ) : Set ℝ :=
  {t | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (∀ x, D x ≤ a*Q x+b*R x) ∧ a*u+b*v=t}

private theorem relax_budgets (Q R D : QuadraticForm ℝ E)
    (hQ : Continuous Q) (hR : Continuous R) (hD : Continuous D)
    (hsum : ∀ x : E, x ≠ 0 → 0 < Q x+R x) {u v m g : ℝ} (hg : m < g)
    (hbest : ∀ x, Q x ≤ u → R x ≤ v → D x ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, Q x ≤ u+δ → R x ≤ v+δ → D x ≤ g := by
  let S := {x | Q x ≤ u+1 ∧ R x ≤ v+1} ∩ {x | g ≤ D x}
  have hS : IsCompact S := (feasible_compact Q R hQ hR hsum (u+1) (v+1)).inter_right
    (isClosed_le continuous_const hD)
  by_cases hn : S.Nonempty
  · let f (x : E) := max (Q x-u) (R x-v)
    have hf : Continuous f := (hQ.sub continuous_const).max (hR.sub continuous_const)
    obtain ⟨z,hz,hm⟩ := hS.exists_isMinOn hn hf.continuousOn
    have hpos : 0 < f z := by
      by_contra! h'
      obtain ⟨h1,h2⟩ := max_le_iff.mp h'
      exact (hg.trans_le hz.2).not_ge (hbest z (by linarith) (by linarith))
    let δ := min 1 (f z/2)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have h1 : δ ≤ 1 := min_le_left _ _
    have h2 : δ ≤ f z/2 := min_le_right _ _
    refine ⟨δ,hδ,?_⟩
    intro x hx hy
    by_contra! hbad
    have hxs : x ∈ S := ⟨⟨by linarith,by linarith⟩,hbad.le⟩
    have hmin := isMinOn_iff.mp hm x hxs
    have hfx : f x ≤ δ := max_le (by linarith) (by linarith)
    linarith
  · refine ⟨1,by norm_num,?_⟩
    intro x hx hy
    by_contra! hbad
    exact hn ⟨x,⟨hx,hy⟩,hbad.le⟩

/-- The two-quadratic duality principle in terms of real quadratic forms and
budgets (squared radii). The last conclusion explicitly attains the dual
infimum when both budgets are positive. -/
theorem duality (Q R D : QuadraticForm ℝ E) (hQ : Continuous Q) (hR : Continuous R)
    (hD : Continuous D) (hsum : ∀ x : E, x ≠ 0 → 0 < Q x+R x)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ z : E, Q z ≤ u ∧ R z ≤ v ∧
      IsGreatest (D '' {x | Q x ≤ u ∧ R x ≤ v}) (D z) ∧
      D z = sInf (dualCosts Q R D u v) ∧
      (0 < u → 0 < v → IsLeast (dualCosts Q R D u v) (D z)) := by
  let S := {x | Q x ≤ u ∧ R x ≤ v}
  have hS := feasible_compact Q R hQ hR hsum u v
  have h0 : (0:E) ∈ S := ⟨by simpa using hu,by simpa using hv⟩
  obtain ⟨z,hz,hm⟩ := hS.exists_isMaxOn ⟨0,h0⟩ hD.continuousOn
  have hbest (x : E) (hx : Q x ≤ u) (hy : R x ≤ v) := isMaxOn_iff.mp hm x ⟨hx,hy⟩
  have hm0 : 0 ≤ D z := by simpa using hbest 0 h0.1 h0.2
  have hweak : D z ∈ lowerBounds (dualCosts Q R D u v) := by
    rintro t ⟨a,b,ha,hb,hdom,rfl⟩
    exact (hdom z).trans (add_le_add (mul_le_mul_of_nonneg_left hz.1 ha)
      (mul_le_mul_of_nonneg_left hz.2 hb))
  have near (g : ℝ) (hg : D z < g) : ∃ t ∈ dualCosts Q R D u v, t ≤ g := by
    obtain ⟨δ,hδ,hbound⟩ := relax_budgets Q R D hQ hR hD hsum hg hbest
    obtain ⟨a,b,ha,hb,hdom,he⟩ := positive_multipliers Q R D
      (show 0 < u+δ by linarith) (show 0 < v+δ by linarith) (hm0.trans hg.le) hsum hbound
    refine ⟨a*u+b*v,⟨a,b,ha,hb,hdom,rfl⟩,?_⟩
    rw [← he]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) ha)
      (mul_le_mul_of_nonneg_left (by linarith) hb)
  obtain ⟨_,hne,_⟩ := near (D z+1) (by linarith)
  refine ⟨z,hz.1,hz.2,⟨mem_image_of_mem _ hz,?_⟩,le_antisymm
    (le_csInf ⟨_,hne⟩ hweak) ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hbest x hx.1 hx.2
  · apply le_of_forall_gt_imp_ge_of_dense
    intro g hg
    obtain ⟨t,ht,hg'⟩ := near g hg
    exact (csInf_le ⟨_,hweak⟩ ht).trans hg'
  · intro hu' hv'
    exact ⟨positive_multipliers Q R D hu' hv' hm0 hsum hbest,hweak⟩

end Finite

section Operators
open scoped RealInnerProductSpace
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private def pairedForm (U V : E →L[ℝ] F) : QuadraticForm ℝ E :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ (fun x y => ⟪U x,V y⟫)
    (by intros; simp [inner_add_left]) (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right]) (by intros; simp [real_inner_smul_right]))

theorem isCompact_sublevel [FiniteDimensional ℝ E] (Q : E →L[ℝ] E)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,Q x⟫) (r : ℝ) :
    IsCompact {x : E | ⟪x,Q x⟫ ≤ r} := by
  let q := pairedForm (ContinuousLinearMap.id ℝ E) Q
  have hc : Continuous q := continuous_id.inner Q.continuous
  have h := feasible_compact q q hc hc (fun x hx => add_pos (hpos x hx) (hpos x hx)) r r
  change IsCompact {x | q x ≤ r}
  simpa only [and_self] using h

/-- Objective values for the true Loewner-order dual of (eq:two-quadratic-dual). -/
def operatorDualCosts [CompleteSpace E] [CompleteSpace F] (Q B : E →L[ℝ] E)
    (T : E →L[ℝ] F) (η ε : ℝ) : Set ℝ :=
  {t | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a • Q+b • B - T.adjoint.comp T).IsPositive ∧
    a*η^2+b*ε^2=t}

/-- Lemma A.1 in the manuscript's operator model, including zero radii
and attainment of the dual optimum at positive radii. -/
theorem two_quadratic_duality [FiniteDimensional ℝ E] [CompleteSpace F]
    (Q B : E →L[ℝ] E) (T : E →L[ℝ] F) (hQ : Q.IsPositive) (hB : B.IsPositive)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,Q x⟫+⟪x,B x⟫) (η ε : ℝ) :
    ∃ h : E, ⟪h,Q h⟫ ≤ η^2 ∧ ⟪h,B h⟫ ≤ ε^2 ∧
      IsGreatest ((fun x => ‖T x‖^2) '' {x | ⟪x,Q x⟫ ≤ η^2 ∧ ⟪x,B x⟫ ≤ ε^2}) (‖T h‖^2) ∧
      ‖T h‖^2 = sInf (operatorDualCosts Q B T η ε) ∧
      (0 < η → 0 < ε → IsLeast (operatorDualCosts Q B T η ε) (‖T h‖^2)) := by
  let q := pairedForm (ContinuousLinearMap.id ℝ E) Q
  let b := pairedForm (ContinuousLinearMap.id ℝ E) B
  let d := pairedForm T T
  have eqD (x : E) : d x = ‖T x‖^2 := real_inner_self_eq_norm_sq _
  have eqCosts : dualCosts q b d (η^2) (ε^2) = operatorDualCosts Q B T η ε := by
    ext t
    have equiv (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
        (∀ x, d x ≤ a*q x+c*b x) ↔ (a • Q+c • B - T.adjoint.comp T).IsPositive := by
      have ident (x : E) : (a • Q+c • B - T.adjoint.comp T).reApplyInnerSelf x =
          a*q x+c*b x-d x := by
        change ⟪a • Q x + c • B x - T.adjoint (T x),x⟫ =
          a*⟪x,Q x⟫+c*⟪x,B x⟫-⟪T x,T x⟫
        rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
          T.adjoint_inner_left,real_inner_comm x (Q x),real_inner_comm x (B x)]
      constructor
      · intro h
        refine ⟨((hQ.smul_of_nonneg ha).add (hB.smul_of_nonneg hc)).isSymmetric.sub
          T.isPositive_adjoint_comp_self.isSymmetric,fun x => ?_⟩
        rw [ident]; exact sub_nonneg.mpr (h x)
      · intro h x
        exact sub_nonneg.mp ((ident x) ▸ h.2 x)
    constructor
    · rintro ⟨a,c,ha,hc,hd,he⟩
      exact ⟨a,c,ha,hc,(equiv _ _ ha hc).mp hd,he⟩
    · rintro ⟨a,c,ha,hc,hd,he⟩
      exact ⟨a,c,ha,hc,(equiv _ _ ha hc).mpr hd,he⟩
  have h := duality q b d (continuous_id.inner Q.continuous) (continuous_id.inner B.continuous)
    (T.continuous.inner T.continuous) hpos (sq_nonneg η) (sq_nonneg ε)
  rw [eqCosts] at h
  obtain ⟨z,hz,hw,hm,he,ha⟩ := h
  refine ⟨z,hz,hw,?_,(eqD z).symm.trans he,fun hη hε => ?_⟩
  · change IsGreatest ((fun x => ‖T x‖^2) '' {x | q x ≤ η^2 ∧ b x ≤ ε^2}) _
    simpa only [show (d : E → ℝ) = fun x => ‖T x‖^2 from funext eqD,eqD] using hm
  · simpa only [eqD] using ha (sq_pos_of_pos hη) (sq_pos_of_pos hε)

end Operators
end Paper.Quadratic
