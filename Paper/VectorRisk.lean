import ScalarPrice.Basic

noncomputable section
namespace Paper.VectorRisk
open Set
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform error bound in the target norm, equation (2.3). -/
def bounds (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ)
    (f : F → G) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x ∈ K, ∀ e : F, ‖e‖ ≤ ε → ‖f (O x + e) - T x‖ ≤ r

def risk [MeasurableSpace F] [MeasurableSpace G] (K : Set E) (O : E →L[ℝ] F)
    (T : E →L[ℝ] G) (ε : ℝ) : ℝ :=
  sInf {r | ∃ f : F → G, Measurable f ∧ bounds K O T ε f r}

def linearRisk (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ) : ℝ :=
  sInf {r | ∃ L : F →L[ℝ] G, bounds K O T ε L r}

theorem bounds_scalar {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (K : Set E) (O : E →L[ℝ] F)
    (T : E →L[ℝ] ℝ) (ε : ℝ) (f : F → ℝ) (r : ℝ) :
    bounds K O T ε f r ↔ ScalarPrice.Bounds K O T ε f r := Iff.rfl

theorem linearBounds_nonempty {K : Set E} (hc : IsCompact K) (O : E →L[ℝ] F)
    (T : E →L[ℝ] G) (ε : ℝ) : {r | ∃ L : F →L[ℝ] G, bounds K O T ε L r}.Nonempty := by
  obtain ⟨c,hc'⟩ := hc.bddAbove_image T.continuous.norm.continuousOn
  exact ⟨max 0 c, 0, le_max_left _ _, fun x hx _ _ => by
    simpa using (hc' (mem_image_of_mem _ hx)).trans (le_max_right 0 c)⟩

theorem risk_le_linearRisk [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
    {K : Set E} (hc : IsCompact K) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ) :
    risk K O T ε ≤ linearRisk K O T ε := by
  apply le_csInf (linearBounds_nonempty hc O T ε)
  rintro r ⟨L,hL⟩
  exact csInf_le (show BddBelow {a | ∃ f : F → G, Measurable f ∧ bounds K O T ε f a}
      from ⟨0, fun _ ⟨_,_,h⟩ => h.1⟩) ⟨L, L.continuous.measurable, hL⟩

end Paper.VectorRisk
