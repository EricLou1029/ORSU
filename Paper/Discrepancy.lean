import Paper.VectorRisk

/-! Section 13. Both discrepancies are realized by the same state. -/
noncomputable section
namespace Paper
open Set
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def physicalBounds {Z : Type*} (obs : Z → F) (target : Z → G) (ε : ℝ)
    (D : F → G) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ z e, ‖e‖ ≤ ε → ‖D (obs z + e) - target z‖ ≤ r

def physicalRisk [MeasurableSpace F] [MeasurableSpace G] {Z : Type*}
    (obs : Z → F) (target : Z → G) (ε : ℝ) : ℝ :=
  sInf {r | ∃ D : F → G, Measurable D ∧ physicalBounds obs target ε D r}

theorem transfer_bounds {Z : Type*} {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] G}
    {obs : Z → F} {target : Z → G} {a b ε r : ℝ} (hb : 0 ≤ b)
    (witness : ∀ z, ∃ x ∈ K, ‖obs z - O x‖ ≤ a ∧ ‖target z - T x‖ ≤ b)
    {D : F → G} (hD : VectorRisk.bounds K O T (ε+a) D r) :
    physicalBounds obs target ε D (r+b) := by
  refine ⟨add_nonneg hD.1 hb, fun z e he => ?_⟩
  obtain ⟨x,hx,ho,ht⟩ := witness z
  have he' : ‖(obs z - O x) + e‖ ≤ ε + a :=
    (norm_add_le _ _).trans (by linarith)
  have h := hD.2 x hx _ he'
  rw [show O x + (obs z - O x + e) = obs z + e by abel] at h
  calc ‖D (obs z+e) - target z‖ ≤ ‖D (obs z+e) - T x‖ + ‖T x - target z‖ :=
         norm_sub_le_norm_sub_add_norm_sub ..
       _ ≤ r+b := add_le_add h (by rwa [norm_sub_rev])

theorem transfer_risk [MeasurableSpace F] [MeasurableSpace G] {Z : Type*}
    {K : Set E} (hc : IsCompact K) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    {obs : Z → F} {target : Z → G} {a b ε : ℝ} (hb : 0 ≤ b)
    (witness : ∀ z, ∃ x ∈ K, ‖obs z - O x‖ ≤ a ∧ ‖target z - T x‖ ≤ b) :
    physicalRisk obs target ε ≤ VectorRisk.risk K O T (ε+a) + b := by
  obtain ⟨c,hc'⟩ := hc.bddAbove_image T.continuous.norm.continuousOn
  have hne : {r | ∃ D : F → G, Measurable D ∧ VectorRisk.bounds K O T (ε+a) D r}.Nonempty :=
    ⟨max 0 c, fun _ => 0, measurable_const, le_max_left _ _, fun x hx _ _ => by
      simpa using (hc' (mem_image_of_mem _ hx)).trans (le_max_right 0 c)⟩
  apply sub_le_iff_le_add.mp
  refine le_csInf hne ?_
  rintro r ⟨D,hm,hD⟩
  apply sub_le_iff_le_add.mpr
  exact csInf_le (show BddBelow {r | ∃ f : F → G, Measurable f ∧ physicalBounds obs target ε f r}
    from ⟨0, fun _ ⟨_,_,h⟩ => h.1⟩) ⟨D,hm,transfer_bounds hb witness hD⟩

theorem background_error (O : E →L[ℝ] F) (T : E →L[ℝ] G) (D : F → G)
    (f₀ x : E) (e : F) :
    T f₀ + D (O (f₀+x)+e-O f₀) - T (f₀+x) = D (O x+e) - T x := by
  simp only [map_add]
  rw [show O f₀ + O x + e - O f₀ = O x + e by abel]
  abel

/-- In the linear case the two effects of a model residual combine in one operator. -/
theorem linear_tail_transfer {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] G}
    {L : F →L[ℝ] G} {ε r a : ℝ} (hL : VectorRisk.bounds K O T ε L r)
    {v h : E} (hv : v ∈ K) (hh : ‖h‖ ≤ a) {e : F} (he : ‖e‖ ≤ ε) :
    ‖L (O (v+h)+e) - T (v+h)‖ ≤ r + a * ‖L.comp O - T‖ := by
  have hsplit : L (O (v+h)+e) - T (v+h) =
      (L (O v+e) - T v) + (L.comp O - T) h := by
    simp only [map_add, sub_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hL.2 v hv e he) (by
    calc ‖(L.comp O - T) h‖ ≤ ‖L.comp O - T‖ * ‖h‖ := (L.comp O - T).le_opNorm _
         _ ≤ _ := by rw [mul_comm a]; gcongr))

end Paper
