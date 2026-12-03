import ScalarPrice.Borel
import ScalarPrice.Geometry
import ScalarPrice.Linear

/-! Proposition 3.2 of the manuscript, *Strict gain for a scalar target*. -/

noncomputable section
open Set
open scoped Pointwise

namespace ScalarPrice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The infimum of the ordinary pairwise distances (used on nonempty compact sets). -/
def setDistance (A B : Set F) : ℝ :=
  sInf ((fun p : F × F => dist p.1 p.2) '' (A ×ˢ B))

/-- Noiseless observations of states attaining the maximum target. -/
def maxObservations (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) : Set F :=
  O '' {x | x ∈ K ∧ T x = sSup (T '' K)}

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem lt_dist_neg {A : Set F} (hc : IsCompact A) (hn : A.Nonempty) {b : ℝ} :
    b < setDistance A (-A) ↔ ∀ y ∈ A, ∀ z ∈ A, b < dist y (-z) := by
  let D := (fun p : F × F => dist p.1 p.2) '' (A ×ˢ (-A))
  have c : IsCompact D := (hc.prod hc.neg).image continuous_dist
  obtain ⟨v,hv⟩ := hn
  have ne : D.Nonempty := ⟨_, (v,-v), ⟨hv, by simpa using hv⟩, rfl⟩
  change b < sInf D ↔ _
  constructor
  · intro h y hy z hz
    exact h.trans_le (csInf_le c.bddBelow ⟨(y,-z), ⟨hy,by simpa using hz⟩,rfl⟩)
  · intro h
    obtain ⟨⟨y,z⟩, ⟨hy,hz⟩, he⟩ := c.sInf_mem ne
    rw [← he]
    simpa using h y hy (-z) hz

omit [FiniteDimensional ℝ E] in
private theorem strict_criterion_at_max {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] ℝ}
    {ε s : ℝ} (hK : IsCompact K) (hε : 0 ≤ ε) (hsym : ∀ x ∈ K, -x ∈ K)
    (hmax : s ∈ T '' K) (hub : ∀ x ∈ K, T x ≤ s) :
    risk K O T ε < s ↔
      2*ε < setDistance (O '' {x | x ∈ K ∧ T x = s}) (-(O '' {x | x ∈ K ∧ T x = s})) := by
  obtain ⟨u,hu,htu⟩ := hmax
  have hn : K.Nonempty := ⟨u,hu⟩
  let A := O '' {x | x ∈ K ∧ T x = s}
  have hA : IsCompact A := (hK.inter_right (isClosed_eq T.continuous continuous_const)).image O.continuous
  have nA : A.Nonempty := ⟨O u,u,⟨hu,htu⟩,rfl⟩
  let D := T '' {x | x ∈ halfDiff K ∧ ‖O x‖ ≤ ε}
  have hD : IsCompact D := ((halfDiff_compact hK).inter_right
    (isClosed_le O.continuous.norm continuous_const)).image T.continuous
  have zD : (0:ℝ) ∈ D := ⟨0,⟨halfDiff_zero hn, by simpa using hε⟩, map_zero T⟩
  rw [risk_eq_ambiguity hK hn hε, lt_dist_neg hA nA]
  change sSup D < s ↔ _
  constructor
  · rintro hr _ ⟨x,⟨hx,htx⟩,rfl⟩ _ ⟨z,⟨hz,htz⟩,rfl⟩
    by_contra! h
    let v := (2:ℝ)⁻¹ • (x - (-z))
    have hv : v ∈ halfDiff K := ⟨x,hx,-z,hsym z hz,rfl⟩
    have ho : ‖O v‖ ≤ ε := by
      rw [dist_eq_norm, sub_neg_eq_add] at h
      dsimp [v]
      rw [map_smul, norm_smul, map_sub, map_neg, sub_neg_eq_add, Real.norm_eq_abs]
      norm_num
      linarith
    have hvs := le_csSup hD.bddAbove (show T v ∈ D from ⟨v,⟨hv,ho⟩,rfl⟩)
    simp only [v,map_smul,map_sub,map_neg,smul_eq_mul,htx,htz] at hvs
    linarith
  · intro h
    obtain ⟨v,⟨⟨x,hx,z,hz,rfl⟩,ho⟩,ht⟩ := hD.sSup_mem ⟨0,zD⟩
    rw [← ht, map_smul, map_sub, smul_eq_mul]
    by_contra! hcontra
    have hx' := hub x hx
    have hz' := hub (-z) (hsym z hz)
    rw [map_neg] at hz'
    have h1 : T x = s := by linarith
    have h2 : T (-z) = s := by rw [map_neg]; linarith
    have hd := h (O x) ⟨x,⟨hx,h1⟩,rfl⟩ (O (-z)) ⟨-z,⟨hsym z hz,h2⟩,rfl⟩
    rw [map_neg, neg_neg, dist_eq_norm] at hd
    rw [map_smul, norm_smul, map_sub, Real.norm_eq_abs] at ho
    norm_num at ho
    linarith

omit [FiniteDimensional ℝ E] in
private theorem exposed_hull {K : Set E} {T : E →L[ℝ] ℝ} {s : ℝ}
    (hub : ∀ x ∈ K, T x ≤ s) :
    {x | x ∈ convexHull ℝ K ∧ T x = s} = convexHull ℝ {x | x ∈ K ∧ T x = s} := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx,ht⟩
    obtain ⟨ι, _, z, w, hz, _, hw, hs, hv⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hzK (i : ι) := hz (mem_range_self i)
    have hsum : ∑ i, w i * (s - T (z i)) = 0 := by
      rw [show (∑ i, w i * (s - T (z i))) = (∑ i, w i)*s - T (∑ i, w i • z i) by
        simp [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,map_sum], hs,hv,ht]
      ring
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
      mul_nonneg (hw i).le (sub_nonneg.mpr (hub _ (hzK i))))).mp hsum
    apply mem_convexHull_of_exists_fintype w z (fun i => (hw i).le) hs _ hv
    intro i
    refine ⟨hzK i, ?_⟩
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left
      (hw i).ne')).symm
  · apply convexHull_min
    · rintro x ⟨hx,ht⟩
      exact ⟨subset_convexHull ℝ K hx,ht⟩
    · exact (convex_convexHull ℝ K).inter
        ((convex_singleton s).linear_preimage T.toLinearMap)

/-- Proposition 3.2. The comparison on the left uses the actual
prior risk, with zero observation and zero noise. -/
theorem scalar_strict_gain {K : Set E} (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) {ε : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (hε : 0 ≤ ε) :
    let S := maxObservations K O T
    let prior := risk K (0 : E →L[ℝ] F) T 0
    (risk K O T ε < prior ↔ 2*ε < setDistance S (-S)) ∧
    (linearRisk K O T ε < prior ↔ 2*ε < setDistance (convexHull ℝ S) (-(convexHull ℝ S))) := by
  dsimp only
  let s := sSup (T '' K)
  have hc := hK.image T.continuous
  have hm : s ∈ T '' K := hc.sSup_mem (hne.image T)
  have hub (x) (hx : x ∈ K) : T x ≤ s := le_csSup hc.bddAbove (mem_image_of_mem T hx)
  obtain ⟨x₀,h₀,ht₀⟩ := hm
  let C := convexHull ℝ K
  have hnC : C.Nonempty := hne.mono (subset_convexHull ℝ K)
  have symC (x : E) (hx : x ∈ C) : -x ∈ C := by
    have ht : -K = K := Set.ext fun t => ⟨fun h => by simpa using hsym (-t) h, hsym t⟩
    have hh : -C = C := (convexHull_neg (𝕜 := ℝ) K).symm.trans (congrArg _ ht)
    exact (show x ∈ -C from hh.symm ▸ hx)
  have hDC : halfDiff C = C := by
    refine Subset.antisymm ?_ ?_
    · simpa [C] using (halfDiff_subset_hull symC)
    · intro x hx
      refine ⟨x,hx,-x,symC x hx,?_⟩
      module
  have hubC (x) (hx : x ∈ C) : T x ≤ s :=
    convexHull_min (show K ⊆ T ⁻¹' Iic s from hub)
      ((convex_Iic s).linear_preimage T.toLinearMap) hx
  have prior : risk K (0 : E →L[ℝ] F) T 0 = s := by
    rw [risk_eq_ambiguity hK hne le_rfl]
    let D := T '' {x | x ∈ halfDiff K ∧ ‖(0 : E →L[ℝ] F) x‖ ≤ 0}
    have h0 : x₀ ∈ halfDiff K := ⟨x₀,h₀,-x₀,hsym x₀ h₀,by module⟩
    have hsD : s ∈ D := ⟨x₀,⟨h0,by simp⟩,ht₀⟩
    have hu : ∀ d ∈ D, d ≤ s := by
      rintro _ ⟨v,⟨hv,_⟩,rfl⟩
      exact hubC v (halfDiff_subset_hull hsym hv)
    exact le_antisymm (csSup_le ⟨s,hsD⟩ hu) (le_csSup ⟨s,hu⟩ hsD)
  rw [prior]
  constructor
  · exact strict_criterion_at_max hK hε hsym ⟨x₀,h₀,ht₀⟩ hub
  · have heq : linearRisk K O T ε = risk C O T ε := by
      rw [linearRisk_eq_ambiguity hK hne hsym hε,
        risk_eq_ambiguity (compact_convexHull hK) hnC hε,hDC]
    rw [heq]
    have crit := strict_criterion_at_max (O := O) (compact_convexHull hK) hε symC
      (show s ∈ T '' C from ⟨x₀,subset_convexHull ℝ K h₀,ht₀⟩) hubC
    have im (Z : Set E) : O '' convexHull ℝ Z = convexHull ℝ (O '' Z) :=
      O.toLinearMap.image_convexHull Z
    rw [exposed_hull hub, im] at crit
    exact crit

end ScalarPrice
