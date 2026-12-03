import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite constraint strong duality with a convex vector budget and a positive
strict budget at the origin. -/
noncomputable section
namespace Paper.Moment
open Set Filter
open scoped Topology
variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]

private theorem slope_nonpos (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ t → t*a ≤ b) : a ≤ 0 := by
  by_contra! hp
  have h' := h ((|b|+1)/a) (div_nonneg (by positivity) hp.le)
  rw [div_mul_cancel₀ _ hp.ne'] at h'
  linarith [le_abs_self b]

/-- A supporting affine functional yields nonnegative cost multipliers.
The proof uses separation of the *open* strictly relaxed attainable budgets. -/
theorem budget_multipliers {P : Set E} (hP : Convex ℝ P) (zeroP : 0 ∈ P)
    (cone : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ P, t • x ∈ P)
    {B : Set (I → ℝ)} (hB : Convex ℝ B) {b₀ : I → ℝ} (hb₀ : b₀ ∈ B) (hpos : ∀ i, 0 < b₀ i)
    (f : E →ₗ[ℝ] (I → ℝ)) (g : E →ₗ[ℝ] ℝ) (m : ℝ) (hm : 0 ≤ m)
    (bound : ∀ x ∈ P, ∀ b ∈ B, (∀ i, f x i ≤ b i) → g x ≤ m) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ x ∈ P, g x ≤ ∑ i, w i*f x i) ∧
      ∀ b ∈ B, ∑ i, w i*b i ≤ m := by
  classical
  let S : Set ((I → ℝ) × ℝ) := {p | ∃ x ∈ P, ∃ b ∈ B, (∀ i, f x i-b i < p.1 i) ∧ p.2 < g x}
  have op : IsOpen S := by
    have decomp : S = ⋃ (x : P) (b : B), {p | (∀ i, f x.val i-b.val i < p.1 i) ∧ p.2 < g x.val} := by
      ext p; simp [S]; grind
    rw [decomp]
    refine isOpen_iUnion (fun x => isOpen_iUnion (fun b => IsOpen.inter ?_ ?_))
    · change IsOpen {p : (I → ℝ) × ℝ | ∀ i, f x.val i-b.val i < p.1 i}
      simpa only [ofPred_forall,Function.comp_apply] using isOpen_iInter_of_finite (fun i : I =>
        isOpen_lt (f := fun _ : (I → ℝ) × ℝ => f x.val i-b.val i) continuous_const
          ((continuous_apply i).comp continuous_fst))
    · exact isOpen_lt continuous_snd continuous_const
  have convex : Convex ℝ S := by
    rintro p ⟨x,hx,b,hb,hf,hg⟩ q ⟨y,hy,c,hc,hf',hg'⟩ a d ha hd had
    refine ⟨a • x + d • y,hP hx hy ha hd had,a • b+d • c,hB hb hc ha hd had,?_,?_⟩
    · intro i
      change (f (a • x+d • y)) i-(a*b i+d*c i) < a*p.1 i+d*q.1 i
      rw [map_add,map_smul,map_smul]
      change a*f x i+d*f y i-(a*b i+d*c i) < _
      by_cases hzero : a = 0
      · have dd : d=1 := by linarith
        simpa [hzero,dd] using hf' i
      · nlinarith only [mul_pos (lt_of_le_of_ne ha (Ne.symm hzero)) (sub_pos.mpr (hf i)),
          mul_nonneg hd (sub_pos.mpr (hf' i)).le]
    · change a*p.2+d*q.2 < g (a • x+d • y)
      rw [map_add,map_smul,map_smul]
      change _ < a*g x+d*g y
      by_cases hzero : a = 0
      · have dd : d=1 := by linarith
        simpa [hzero,dd] using hg'
      · nlinarith only [mul_pos (lt_of_le_of_ne ha (Ne.symm hzero)) (sub_pos.mpr hg),
          mul_nonneg hd (sub_pos.mpr hg').le]
  have outside : ((0 : I → ℝ),m) ∉ S := by
    rintro ⟨x,hx,b,hb,hi,hm'⟩
    exact (bound x hx b hb (fun i => by have h := hi i; change f x i-b i < 0 at h; linarith)).not_gt hm'
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point convex op outside
  let t₀ := L (0,1)
  let l := fun i : I => L (Pi.single i 1,0)
  have expand (u : I → ℝ) (r : ℝ) : L (u,r) = (∑ i, l i*u i)+t₀*r := by
    have rep : (u,r) = (∑ i, u i • (Pi.single i 1,(0:ℝ))) + r • ((0:I → ℝ),1) := by
      ext j <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
    rw [rep,map_add,map_sum,map_smul]
    simp only [map_smul,smul_eq_mul,l,t₀,mul_comm]
  have obj : 0 < t₀ := by
    have hh := hL (0,-1) (show ((0 : I → ℝ),(-1:ℝ)) ∈ S from
      ⟨0,zeroP,b₀,hb₀,fun i => by simpa using hpos i,by simp⟩)
    rw [expand,expand] at hh
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,mul_neg_one] at hh
    by_contra! bad
    linarith only [hh,mul_nonpos_of_nonpos_of_nonneg bad hm,bad]
  have boundary (x : E) (hx : x ∈ P) (b : I → ℝ) (hb : b ∈ B) (u : I → ℝ)
      (hu : ∀ i, f x i-b i ≤ u i) :
      L (u,g x) ≤ L (0,m) := by
    let z := fun t : ℝ => (fun i => u i+t,g x-t)
    have cont : Continuous (fun t => L (z t)) := by dsimp [z]; fun_prop
    have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), L (z t) ≤ L (0,m) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      exact (hL _ ⟨x,hx,b,hb,fun i => (hu i).trans_lt (lt_add_of_pos_right _ ht'),by dsimp [z]; linarith⟩).le
    have hlim := le_of_tendsto cont.continuousAt.continuousWithinAt ev
    simpa [z] using hlim
  have nonpos (i : I) : l i ≤ 0 := by
    apply slope_nonpos (l i) (t₀*m)
    intro t ht
    have ub (j : I) : f 0 j-b₀ j ≤ (Pi.single i t : I → ℝ) j := by
      rw [map_zero,Pi.zero_apply,zero_sub,Pi.single_apply]
      split <;> linarith [hpos j]
    have h := boundary 0 zeroP b₀ hb₀ (Pi.single i t) ub
    rw [map_zero,expand,expand] at h
    simpa [Pi.single_apply,mul_ite,mul_comm] using h
  let w := fun i => -l i/t₀
  have scaled (i : I) : t₀*w i = -l i := by dsimp [w]; field_simp
  have major (x : E) (hx : x ∈ P) (b : I → ℝ) (hb : b ∈ B) :
      g x-(∑ i, w i*f x i)+(∑ i, w i*b i) ≤ m := by
    have h := boundary x hx b hb (f x-b) (fun _ => le_rfl)
    rw [expand,expand] at h
    simp only [Pi.zero_apply,Pi.sub_apply,mul_zero,Finset.sum_const_zero,zero_add] at h
    apply (mul_le_mul_iff_right₀ obj).mp
    rw [mul_add,mul_sub,Finset.mul_sum,Finset.mul_sum]
    simp only [← mul_assoc,scaled,neg_mul,Finset.sum_neg_distrib] at *
    simp_rw [mul_sub] at h
    rw [Finset.sum_sub_distrib] at h
    linarith
  refine ⟨w,fun i => div_nonneg (neg_nonneg.mpr (nonpos i)) obj.le,?_,?_⟩
  · intro x hx
    have slope := slope_nonpos (g x-∑ i, w i*f x i) (m-∑ i, w i*b₀ i) (by
      intro t ht
      have h := major (t • x) (cone _ ht x hx) b₀ hb₀
      simp only [map_smul,Pi.smul_apply,smul_eq_mul] at h
      simp_rw [mul_left_comm (w _) t] at h
      rw [← Finset.mul_sum] at h
      linarith)
    exact sub_nonpos.mp slope
  · intro b hb
    simpa using major 0 zeroP b hb
end Paper.Moment

