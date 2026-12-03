import ScalarPrice.Prices
import ScalarPrice.Borel
import ScalarPrice.Linear
import ScalarPrice.Geometry

noncomputable section
namespace ScalarPrice
open Set
open scoped ENNReal

variable {n : ℕ} {K : Set (Space n)}

/-- The value in dimension zero is one, including when the unit sphere is empty. -/
def hyperplanePrice (K : Set (Space n)) : ℝ≥0∞ :=
  1 ⊔ ⨆ (u : {u : Space n // ‖u‖ = 1}), experimentPrice K (hyperObs u.val) (hyperTarget u.val) 0

theorem experimentPrice_le_iff {m : ℕ} (hK : IsCompact K) (hne : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] ℝ)
    {ε b : ℝ} (he : 0 ≤ ε) (hb : 1 ≤ b) :
    experimentPrice K O T ε ≤ ENNReal.ofReal b ↔
      ambiguity (convexHull ℝ K) O T ε ≤ b * ambiguity (halfDiff K) O T ε := by
  rw [experimentPrice, risk_eq_ambiguity hK hne he, linearRisk_eq_ambiguity hK hne hsym he]
  have hz := halfDiff_zero hne
  exact quotient_le_iff
    (ambiguity_nonneg (compact_convexHull hK) (halfDiff_subset_hull hsym hz) O T he)
    (ambiguity_nonneg (halfDiff_compact hK) hz O T he) hb

theorem allPrice_le_dilation (hK : IsCompact K) (hne : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) : allPrice K ≤ dilationPrice K := by
  apply le_iInf
  rintro ⟨b,hb,hi⟩
  refine iSup_le fun m => iSup_le fun O => iSup_le fun T => iSup_le fun ε => ?_
  apply (experimentPrice_le_iff hK hne hsym O T ε.property hb).2
  exact ambiguity_le_mul (halfDiff_compact hK) (halfDiff_subset_hull hsym (halfDiff_zero hne))
    hb hi O T ε.property

private theorem one_le_exact (hK : IsCompact K) (hne : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) : 1 ≤ exactPrice K := by
  let O : Space n →L[ℝ] Space 0 := 0
  let T : Space n →L[ℝ] ℝ := 0
  have zeroAmb (S : Set (Space n)) (hz : (0 : Space n) ∈ S) : ambiguity S O T 0 = 0 := by
    have he : (T '' {x | x ∈ S ∧ ‖O x‖ ≤ 0}) = {0} := by
      ext y
      constructor
      · rintro ⟨x, _, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, ⟨hz, by simp⟩, map_zero T⟩
    rw [ambiguity, he, csSup_singleton]
  have he : experimentPrice K O T 0 = 1 := by
    rw [experimentPrice, risk_eq_ambiguity hK hne le_rfl, linearRisk_eq_ambiguity hK hne hsym le_rfl,
      zeroAmb _ (halfDiff_zero hne), zeroAmb _ (halfDiff_subset_hull hsym (halfDiff_zero hne))]
    simp [quotient]
  rw [← he]
  exact le_iSup_of_le 0 (le_iSup_of_le O (le_iSup_of_le T le_rfl))

theorem hyper_le_exact (hK : IsCompact K) (hne : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) : hyperplanePrice K ≤ exactPrice K := by
  refine sup_le (one_le_exact hK hne hsym) (iSup_le fun u => ?_)
  exact le_iSup_of_le n (le_iSup_of_le (hyperObs u.val) (le_iSup_of_le (hyperTarget u.val) le_rfl))

theorem dilation_le_hyper (hK : IsCompact K) (hne : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (hstar : StarConvex ℝ 0 K) : dilationPrice K ≤ hyperplanePrice K := by
  by_cases htop : hyperplanePrice K = ⊤
  · simp [htop]
  let b := (hyperplanePrice K).toReal
  have heq : ENNReal.ofReal b = hyperplanePrice K := ENNReal.ofReal_toReal htop
  have hb : 1 ≤ b := by
    simpa [b] using ENNReal.toReal_mono htop (show 1 ≤ hyperplanePrice K from le_sup_left)
  have hi := dilation_of_hyper hK hne hsym hstar hb (by
    intro u hu
    apply (experimentPrice_le_iff hK hne hsym _ _ le_rfl hb).1
    rw [heq]
    exact (le_iSup (fun v : {v : Space n // ‖v‖ = 1} =>
      experimentPrice K (hyperObs v.val) (hyperTarget v.val) 0) ⟨u,hu⟩).trans le_sup_right)
  rw [← heq]
  exact iInf_le (fun t : {t : ℝ // 1 ≤ t ∧ ∀ x ∈ convexHull ℝ K, t⁻¹ • x ∈ halfDiff K} =>
    ENNReal.ofReal t.val) ⟨b,hb,hi⟩

end ScalarPrice
