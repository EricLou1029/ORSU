import ScalarPrice.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
namespace ScalarPrice
open Set
open scoped ENNReal NNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The paper's quotient, including its two zero-denominator conventions. -/
def quotient (l r : ℝ) : ℝ≥0∞ :=
  if r = 0 then (if l = 0 then 1 else ⊤) else ENNReal.ofReal (l / r)

theorem quotient_le_iff {l r b : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 1 ≤ b) :
    quotient l r ≤ ENNReal.ofReal b ↔ l ≤ b * r := by
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  by_cases h : r = 0
  · subst r
    by_cases h' : l = 0
    · subst l
      simpa [quotient] using (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal b from
        by simpa using ENNReal.ofReal_le_ofReal hb)
    · simp [quotient, h', not_le.mpr (lt_of_le_of_ne hl (Ne.symm h'))]
  · simp [quotient, h, ENNReal.ofReal_le_ofReal_iff hb₀,
      div_le_iff₀ (lt_of_le_of_ne hr (Ne.symm h))]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def experimentPrice [MeasurableSpace F] (K : Set E) (O : E →L[ℝ] F)
    (T : E →L[ℝ] ℝ) (ε : ℝ) : ℝ≥0∞ :=
  quotient (linearRisk K O T ε) (risk K O T ε)

def exactPrice (K : Set E) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (O : E →L[ℝ] Space m) (T : E →L[ℝ] ℝ), experimentPrice K O T 0

def allPrice (K : Set E) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (O : E →L[ℝ] Space m) (T : E →L[ℝ] ℝ) (ε : ℝ≥0),
    experimentPrice K O T ε

/-- Geometric price. The infimum of an empty family in ENNReal is infinity. -/
def dilationPrice (K : Set E) : ℝ≥0∞ :=
  ⨅ (b : {b : ℝ // 1 ≤ b ∧ ∀ x ∈ convexHull ℝ K, b⁻¹ • x ∈ halfDiff K}),
    ENNReal.ofReal b.val

theorem exactPrice_le_allPrice (K : Set E) : exactPrice K ≤ allPrice K := by
  refine iSup_le fun m => iSup_le fun O => iSup_le fun T => ?_
  exact le_iSup_of_le m (le_iSup_of_le O (le_iSup_of_le T
    (le_iSup_of_le (0 : ℝ≥0) le_rfl)))

theorem ambiguity_nonneg {S : Set E} (hc : IsCompact S) (hz : (0:E) ∈ S)
    (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ ambiguity S O T ε := by
  have hi : (0 : ℝ) ∈ T '' {x | x ∈ S ∧ ‖O x‖ ≤ ε} :=
    ⟨0, ⟨hz, by simpa using hε⟩, map_zero T⟩
  exact le_csSup ((hc.image T.continuous).bddAbove.mono
    (image_mono (fun _ hx => hx.1))) hi

theorem ambiguity_le_mul {C D : Set E} (hD : IsCompact D) (hz : (0:E) ∈ C)
    {b : ℝ} (hb : 1 ≤ b) (hi : ∀ x ∈ C, b⁻¹ • x ∈ D)
    (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ambiguity C O T ε ≤ b * ambiguity D O T ε := by
  have bp : 0 < b := zero_lt_one.trans_le hb
  refine csSup_le ⟨T 0, 0, ⟨hz, by simpa using hε⟩, rfl⟩ ?_
  rintro _ ⟨x, ⟨hx, hOx⟩, rfl⟩
  have ho : ‖O (b⁻¹ • x)‖ ≤ ε := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr bp)]
    calc b⁻¹ * ‖O x‖ ≤ 1 * ‖O x‖ :=
           mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hb) (norm_nonneg _)
         _ ≤ ε := by simpa using hOx
  have ht : T (b⁻¹ • x) ≤ ambiguity D O T ε :=
    le_csSup ((hD.image T.continuous).bddAbove.mono (image_mono (fun _ hy => hy.1)))
      ⟨_, ⟨hi _ hx, ho⟩, rfl⟩
  rw [map_smul, smul_eq_mul] at ht
  calc T x = b * (b⁻¹ * T x) := by field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left ht bp.le

end ScalarPrice
