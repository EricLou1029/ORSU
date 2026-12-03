import Paper.FiberRisk

/-! Transfer from an outer class to a signal class through half differences (§3). -/
noncomputable section
namespace Paper.VectorRisk
open Set
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace F] [MeasurableSpace G]

theorem risk_mono {K C : Set E} (hc : IsCompact C) (hK : K ⊆ C) (O : E →L[ℝ] F)
    (T : E →L[ℝ] G) {ε η : ℝ} (hε : ε ≤ η) : risk K O T ε ≤ risk C O T η := by
  obtain ⟨b,hb⟩ := hc.bddAbove_image T.continuous.norm.continuousOn
  let P := fun (S : Set E) (e : ℝ) => {r | ∃ f : F → G, Measurable f ∧ bounds S O T e f r}
  have hnonempty : (P C η).Nonempty := by
    refine ⟨max 0 b,fun _ => 0,measurable_const,le_max_left _ _,?_⟩
    intro x hx _ _
    simpa using (hb (mem_image_of_mem (fun x => ‖T x‖) hx)).trans (le_max_right 0 b)
  apply le_csInf hnonempty
  rintro r ⟨f,hm,hr⟩
  exact csInf_le (show BddBelow (P K ε) from ⟨0,fun _ ⟨_,_,h⟩ => h.1⟩)
    ⟨f,hm,hr.1,fun x hx e he => hr.2 x (hK hx) e (he.trans hε)⟩

/-- Apply an exact kernel-radius identity on the outer class at the enlarged
noise level, including the error guarantee for each of its minimax rules. -/
theorem recovery_transfer {K C : Set E} (hK : IsCompact K) (hC : IsCompact C) (outer : K ⊆ C)
    {c : ℝ} (hc : 1 ≤ c) (inner : ∀ x ∈ C, c⁻¹ • x ∈ ScalarPrice.halfDiff K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] G) {ε : ℝ} (he : 0 ≤ ε)
    (sharp : ∃ x ∈ C, ‖O x‖ ≤ c*ε ∧ risk C O T (c*ε) = ‖T x‖) :
    c⁻¹ * risk C O T (c*ε) ≤ risk K O T ε ∧ risk K O T ε ≤ risk C O T ε ∧
    ∀ L : F → G, bounds C O T ε L (risk C O T ε) → bounds K O T ε L (c*risk K O T ε) := by
  have hp : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨x,hx,ho,hr⟩ := sharp
  have hobs : ‖O (c⁻¹ • x)‖ ≤ ε := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul]
    exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using ho)
  have hl := ambiguity_le_vector_risk hK O T (inner _ hx) hobs
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← hr] at hl
  refine ⟨hl,risk_mono hC outer O T le_rfl,?_⟩
  intro L hL
  have monotone := risk_mono hC (Subset.rfl (s := C)) O T (show ε ≤ c*ε by nlinarith)
  have full : risk C O T (c*ε) ≤ c*risk K O T ε := by
    have hh := mul_le_mul_of_nonneg_left hl hp.le
    rwa [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at hh
  exact ⟨hL.1.trans (monotone.trans full),fun x hx e he => (hL.2 x (outer hx) e he).trans (monotone.trans full)⟩

end Paper.VectorRisk
