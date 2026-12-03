import ScalarPrice.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

open Set Metric
open scoped Pointwise BigOperators

namespace ScalarPrice

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Compactness of the finite-dimensional hull, using Carathéodory and compact
families of barycentric coordinates and vertices of each permitted size. -/
theorem compact_convexHull {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  let points (n : ℕ) : Set E := (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
    ((stdSimplex ℝ (Fin n)) ×ˢ (Set.univ.pi (fun _ : Fin n => K)))
  have hc (n : ℕ) : IsCompact (points n) :=
    ((isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hK)).image (by fun_prop)
  have heq : convexHull ℝ K = ⋃ n : Fin (Module.finrank ℝ E + 2), points n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hι, z, w, hz, hi, hw, hs, hv⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let n := Fintype.card ι
      have hn : n ≤ Module.finrank ℝ E + 1 := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨⟨n, by omega⟩, (w ∘ e, z ∘ e), ⟨⟨fun i => (hw _).le, ?_⟩, ?_⟩, ?_⟩
      · exact (e.sum_comp w).trans hs
      · exact fun i _ => hz (mem_range_self (e i))
      · exact (e.sum_comp (fun i => w i • z i)).trans hv
    · intro hx
      obtain ⟨n, ⟨⟨w,z⟩, ⟨hw,hz⟩, rfl⟩⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i trivial) rfl
  rw [heq]
  exact isCompact_iUnion fun n => hc n.val

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem linearRisk_lower {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] ℝ}
    {ε r : ℝ} {L : F →L[ℝ] ℝ} (hb : Bounds K O T ε L r)
    {x : E} (hx : x ∈ convexHull ℝ K) (hOx : ‖O x‖ ≤ ε) : T x ≤ r := by
  let e := -O x
  have he : ‖e‖ ≤ ε := by simpa [e] using hOx
  let f := T - L.comp O
  have sub : K ⊆ f ⁻¹' Iic (r + L e) := by
    intro z hz
    have h := (abs_le.mp (hb.2 z hz e he)).1
    rw [map_add] at h
    change T z - L (O z) ≤ r + L e
    linarith
  have hconv : Convex ℝ (f ⁻¹' Iic (r + L e)) :=
    (convex_Iic _).linear_preimage f.toLinearMap
  have h := convexHull_min sub hconv hx
  change T x - L (O x) ≤ r + L (-O x) at h
  rw [map_neg] at h
  linarith

/-- Strictly above the vertical slice of the joint data/target body, a
separating functional can be normalized to a linear decoder. -/
private theorem separator_decoder {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] ℝ}
    {ε r : ℝ} (hC : IsCompact (convexHull ℝ K)) (hzero : (0 : E) ∈ convexHull ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hε : 0 ≤ ε) (hr : 0 < r)
    (hslice : ∀ x ∈ convexHull ℝ K, ‖O x‖ ≤ ε → T x < r) :
    ∃ L : F →L[ℝ] ℝ, Bounds K O T ε L r := by
  let C := convexHull ℝ K
  let B := closedBall (0 : F) ε
  let A : E × F →ₗ[ℝ] F × ℝ :=
    ((O.toLinearMap.comp (LinearMap.fst ℝ E F)) + LinearMap.snd ℝ E F).prod
      (T.toLinearMap.comp (LinearMap.fst ℝ E F))
  let J := A '' (C ×ˢ B)
  have hJc : IsCompact J :=
    (hC.prod (isCompact_closedBall (0 : F) ε)).image A.continuous_of_finiteDimensional
  have hJv : Convex ℝ J :=
    ((convex_convexHull ℝ K).prod (convex_closedBall (0 : F) ε)).linear_image A
  have hJ : ((0 : F), r) ∉ J := by
    rintro ⟨⟨x,e⟩, ⟨hx,he⟩, h⟩
    have hy : O x + e = 0 := congrArg Prod.fst h
    have ht : T x = r := congrArg Prod.snd h
    have hnorm : ‖e‖ ≤ ε := by simpa [B, mem_closedBall] using he
    have : e = -(O x) := eq_neg_of_add_eq_zero_right hy
    have hOx : ‖O x‖ ≤ ε := by simpa [this] using hnorm
    exact (hslice x hx hOx).ne ht
  obtain ⟨g, a, hg, hsep⟩ := geometric_hahn_banach_closed_point hJv hJc.isClosed hJ
  have origin : (0 : F × ℝ) ∈ J :=
    ⟨0, ⟨hzero, by simpa [B, mem_closedBall] using hε⟩, A.map_zero⟩
  have ha : 0 < a := by simpa using hg _ origin
  let c := g (0,1)
  have hSplit (y : F) (t : ℝ) : g (y,t) = g (y,0) + t*c := by
    have eqp : (y,t) = (y,0) + t • ((0 : F),(1 : ℝ)) := by simp
    rw [eqp, map_add, map_smul]
    rfl
  have hzeroG : g (0,0) = 0 := g.map_zero
  have har : a < r*c := by simpa only [hSplit 0 r, hzeroG, zero_add] using hsep
  have hc : 0 < c := (mul_pos_iff_of_pos_left hr).mp (ha.trans har)
  let L : F →L[ℝ] ℝ := (-c⁻¹) • (g.comp (ContinuousLinearMap.inl ℝ F ℝ))
  have formula (y : F) : L y = -(g (y,0) / c) := by simp [L, div_eq_mul_inv, mul_comm]
  have upper (x : E) (hx : x ∈ K) (e : F) (he : ‖e‖ ≤ ε) :
      T x - L (O x + e) ≤ r := by
    have mem : (O x + e, T x) ∈ J :=
      ⟨(x,e), ⟨subset_convexHull ℝ K hx, by simpa [B, mem_closedBall] using he⟩, rfl⟩
    have h := (hg _ mem).trans har
    rw [hSplit] at h
    rw [formula]
    apply (mul_le_mul_iff_of_pos_right hc).mp
    rw [sub_neg_eq_add, add_mul, div_mul_cancel₀ _ hc.ne']
    linarith
  refine ⟨L, hr.le, ?_⟩
  intro x hx e he
  have h1 := upper x hx e he
  have h2 := upper (-x) (hsym x hx) (-e) (by simpa using he)
  rw [map_neg, map_neg, ← neg_add, map_neg] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For a symmetric compact state class, the scalar linear error is the
largest feasible target value on its convex hull. -/
theorem linearRisk_eq_ambiguity {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] ℝ}
    {ε : ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (hε : 0 ≤ ε) : linearRisk K O T ε = ambiguity (convexHull ℝ K) O T ε := by
  have hC := compact_convexHull hK
  obtain ⟨x₀,hx₀⟩ := hne
  have hzero : (0 : E) ∈ convexHull ℝ K := by
    have h := (convex_convexHull ℝ K) (subset_convexHull ℝ K hx₀)
      (subset_convexHull ℝ K (hsym _ hx₀)) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_neg, add_neg_cancel] using h
  let S := T '' {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε}
  have hS : BddAbove S :=
    (hC.image T.continuous).bddAbove.mono (image_mono fun x hx => hx.1)
  have h0S : (0 : ℝ) ∈ S := ⟨0, ⟨hzero, by simpa using hε⟩, map_zero T⟩
  let u := ambiguity (convexHull ℝ K) O T ε
  have hu : 0 ≤ u := le_csSup hS h0S
  have feasible (r : ℝ) (hr : u < r) : ∃ L : F →L[ℝ] ℝ, Bounds K O T ε L r :=
    separator_decoder hC hzero hsym hε (hu.trans_lt hr)
      (fun x hx hOx => (le_csSup hS ⟨x, ⟨hx,hOx⟩,rfl⟩).trans_lt hr)
  have bdd : BddBelow {r | ∃ L : F →L[ℝ] ℝ, Bounds K O T ε L r} :=
    ⟨0, fun _ ⟨_,h⟩ => h.1⟩
  refine le_antisymm ?_ ?_
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    exact csInf_le bdd (feasible r hr)
  · apply le_csInf ⟨u+1, feasible _ (by linarith)⟩
    rintro r ⟨L,hL⟩
    exact csSup_le ⟨0,h0S⟩ (fun _ ⟨x, ⟨hx,hOx⟩, e⟩ => e ▸ linearRisk_lower hL hx hOx)

end ScalarPrice
