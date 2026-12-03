import Paper.FiberRisk
import Mathlib.Analysis.Convex.Radon

/-! A finite certificate for the radius in the fixed-experiment limit (Appendix J). -/
noncomputable section
namespace Paper.VectorRisk
open Set Metric
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private def radii (S : Set G) := {r : ℝ | 0 ≤ r ∧ ∃ c : G, ∀ z ∈ S, ‖c-z‖ ≤ r}

omit [NormedSpace ℝ G] in
private theorem radii_bdd (S : Set G) : BddBelow (radii S) := ⟨0,fun _ h => h.1⟩

omit [NormedSpace ℝ G] in
private theorem radii_nonempty {S : Set G} (hc : IsCompact S) : (radii S).Nonempty := by
  obtain ⟨b,hb⟩ := hc.bddAbove_image continuous_norm.continuousOn
  exact ⟨max 0 b,le_max_left _ _,0,fun x hx => by
    simpa using (hb (mem_image_of_mem _ hx)).trans (le_max_right 0 b)⟩

omit [NormedSpace ℝ G] in
theorem radius_mono_compact {S U : Set G} (h : S ⊆ U) (hc : IsCompact U) :
    fiberRadius S ≤ fiberRadius U := by
  apply le_csInf (radii_nonempty hc)
  rintro r ⟨hr,c,hc'⟩
  exact csInf_le (radii_bdd S) ⟨hr,c,fun x hx => hc' x (h hx)⟩

omit [NormedSpace ℝ G] in
theorem tuple_radius_continuous (k : ℕ) :
    Continuous (fun u : Fin k → G => fiberRadius (range u)) := by
  have lip (u v : Fin k → G) : fiberRadius (range u) ≤ fiberRadius (range v) + dist u v := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (radii_nonempty (finite_range v).isCompact)
    rintro r ⟨hr,c,hc⟩
    apply sub_le_iff_le_add.mpr
    apply csInf_le (radii_bdd _)
    refine ⟨add_nonneg hr dist_nonneg,c,?_⟩
    rintro _ ⟨i,rfl⟩
    calc ‖c-u i‖ ≤ ‖c-v i‖+‖v i-u i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
         _ ≤ r+dist u v := add_le_add (hc _ (mem_range_self i))
           (by simpa [← dist_eq_norm,dist_comm (v i) (u i)] using (dist_le_pi_dist u v i))
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  constructor <;> linarith [lip u v,lip v u,dist_comm u v]

/-- Some tuple of at most dimension plus one points of a compact nonempty
fiber has exactly the same enclosing radius as the whole fiber. -/
theorem radius_finite_certificate [FiniteDimensional ℝ G] {S : Set G} (hc : IsCompact S)
    (hn : S.Nonempty) : ∃ u : Fin (Module.finrank ℝ G + 1) → G,
      range u ⊆ S ∧ fiberRadius (range u) = fiberRadius S := by
  classical
  let k := Module.finrank ℝ G + 1
  let P := Set.pi (univ : Set (Fin k)) (fun _ => S)
  obtain ⟨x,hx⟩ := hn
  have compactP : IsCompact P := isCompact_univ_pi (fun _ => hc)
  have nonemptyP : P.Nonempty := ⟨fun _ => x,fun _ _ => hx⟩
  obtain ⟨u,hu,maximal⟩ := compactP.exists_isMaxOn nonemptyP (tuple_radius_continuous k).continuousOn
  have inc : range u ⊆ S := by rintro _ ⟨i,rfl⟩; exact hu i (mem_univ _)
  refine ⟨u,inc,(radius_mono_compact inc hc).antisymm ?_⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hnonneg := le_csInf (radii_nonempty (finite_range u).isCompact) (fun _ h => h.1)
  have hr0 : 0 ≤ r := hnonneg.trans (le_of_lt hr)
  have hi : (⋂ z : S, closedBall (z:G) r).Nonempty := by
    apply Convex.helly_theorem_compact' (𝕜 := ℝ) (fun z => convex_closedBall _ _) (fun z => isCompact_closedBall _ _)
    intro I hcard
    let a := I.equivFin
    let t : Fin k → G := fun j => if h : j.val < I.card then ((a.symm ⟨j.val,h⟩).val : G) else x
    have ht : t ∈ P := by
      intro j _
      dsimp [t]
      split
      · exact Subtype.property _
      · exact hx
    have htlt : fiberRadius (range t) < r := (maximal ht).trans_lt hr
    obtain ⟨b,⟨_,c,hc'⟩,hb⟩ := exists_lt_of_csInf_lt
      (radii_nonempty (finite_range t).isCompact) htlt
    refine ⟨c,mem_iInter₂.mpr (fun z hz => ?_)⟩
    let i := a ⟨z,hz⟩
    let j : Fin k := ⟨i.val,lt_of_lt_of_le i.isLt hcard⟩
    have he : t j = (z:G) := by simp [t,j,i,a]
    have hm := hc' _ (mem_range_self j)
    simpa [he,mem_closedBall,dist_eq_norm] using hm.trans hb.le
  obtain ⟨c,hc'⟩ := hi
  apply csInf_le (radii_bdd S)
  exact ⟨hr0,c,fun z hz => by simpa [mem_closedBall,dist_eq_norm] using mem_iInter.mp hc' ⟨z,hz⟩⟩

/-- A compact relation has a single fiber attaining its largest radius.
At most dimension plus one pairs with that same datum certify the maximum. -/
theorem largest_fiber_certificate {F : Type*} [TopologicalSpace F] [T2Space F]
    [FiniteDimensional ℝ G] {R : Set (F × G)} (hR : IsCompact R) (hn : R.Nonempty) :
    ∃ y : F, ∃ u : Fin (Module.finrank ℝ G + 1) → G,
      (∀ i, (y,u i) ∈ R) ∧
      fiberRadius (range u) = fiberRadius {z : G | (y,z) ∈ R} ∧
      ∀ y' : F, {z : G | (y',z) ∈ R}.Nonempty →
        fiberRadius {z : G | (y',z) ∈ R} ≤ fiberRadius (range u) := by
  classical
  let k := Module.finrank ℝ G + 1
  let i₀ : Fin k := ⟨0,Nat.zero_lt_succ _⟩
  let T := Set.pi (univ : Set (Fin k)) (fun _ => R) ∩
    {p : Fin k → F × G | ∀ i, (p i).1 = (p i₀).1}
  have hc : IsCompact T := by
    apply (isCompact_univ_pi (fun _ => hR)).inter_right
    rw [show {p : Fin k → F × G | ∀ i, (p i).1 = (p i₀).1} =
        ⋂ i, {p : Fin k → F × G | (p i).1 = (p i₀).1} by ext; simp]
    exact isClosed_iInter (fun i => isClosed_eq (continuous_apply i).fst (continuous_apply i₀).fst)
  obtain ⟨z,hz⟩ := hn
  have hne : T.Nonempty := ⟨fun _ => z,fun _ _ => hz,fun _ => rfl⟩
  let g := fun p : Fin k → F × G => fiberRadius (range (fun i => (p i).2))
  have cg : Continuous g := (tuple_radius_continuous k).comp
    (continuous_pi (fun i => (continuous_apply i).snd))
  obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hne cg.continuousOn
  let y := (p i₀).1
  let u := fun i => (p i).2
  have hu (i) : (y,u i) ∈ R := by
    change ((p i₀).1,(p i).2) ∈ R
    rw [← hp.2 i]
    exact hp.1 i (mem_univ _)
  have bound (b : F) (hb : {z : G | (b,z) ∈ R}.Nonempty) :
      fiberRadius {z : G | (b,z) ∈ R} ≤ fiberRadius (range u) := by
    have compactB : IsCompact {z : G | (b,z) ∈ R} := by
      have h : {z : G | (b,z) ∈ R} ⊆ Prod.snd '' R := fun z hz => ⟨(b,z),hz,rfl⟩
      exact (hR.image continuous_snd).of_isClosed_subset (hR.isClosed.preimage (continuous_const.prodMk continuous_id)) h
    obtain ⟨t,ht,he⟩ := radius_finite_certificate compactB hb
    let q := fun i => (b,t i)
    have hq : q ∈ T := ⟨fun i _ => ht (mem_range_self i),fun _ => rfl⟩
    rw [← he]
    exact hm hq
  refine ⟨y,u,hu,?_,bound⟩
  have inc : range u ⊆ {z : G | (y,z) ∈ R} := by rintro _ ⟨i,rfl⟩; exact hu i
  have compactY : IsCompact {z : G | (y,z) ∈ R} := (hR.image continuous_snd).of_isClosed_subset
    (hR.isClosed.preimage (continuous_const.prodMk continuous_id)) (fun z hz => ⟨(y,z),hz,rfl⟩)
  exact (radius_mono_compact inc compactY).antisymm (bound y ⟨u i₀,hu i₀⟩)

end Paper.VectorRisk
