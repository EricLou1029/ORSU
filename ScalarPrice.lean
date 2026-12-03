import ScalarPrice.Comparison
import ScalarPrice.Attainment

/-! The geometric characterization of the scalar linearization price. -/
noncomputable section
namespace ScalarPrice
open Set
open scoped ENNReal NNReal

variable {n : ℕ} {K : Set (Space n)}

/-- On a nonempty sphere the dimension-zero convention adds no value to the supremum. -/
theorem hyperplanePrice_eq_iSup (hK : IsCompact K) (hne : K.Nonempty)
    (hu : ∃ u : Space n, ‖u‖ = 1) :
    hyperplanePrice K =
      ⨆ (u : {u : Space n // ‖u‖ = 1}), experimentPrice K (hyperObs u.val) (hyperTarget u.val) 0 := by
  obtain ⟨u,hu⟩ := hu
  let O := hyperObs u
  let T := hyperTarget u
  let r := risk K O T 0
  let l := linearRisk K O T 0
  have hr : 0 ≤ r := by
    dsimp [r]
    rw [risk_eq_ambiguity hK hne le_rfl]
    exact ambiguity_nonneg (halfDiff_compact hK) (halfDiff_zero hne) _ _ le_rfl
  obtain ⟨L,hL⟩ := linearRisk_attained (O := O) (T := T) hK hne (le_refl (0 : ℝ))
  have hrl : r ≤ l := csInf_le
    (show BddBelow {a | ∃ f : Space n → ℝ, Measurable f ∧ Bounds K O T 0 f a} from
      ⟨0, fun _ ⟨_,_,h⟩ => h.1⟩) ⟨L,L.continuous.measurable,hL⟩
  have hp : 1 ≤ experimentPrice K O T 0 := by
    change 1 ≤ quotient l r
    by_cases hz : r = 0
    · by_cases hl : l = 0 <;> simp [quotient,hz,hl]
    · have hrat : 1 ≤ l / r := (one_le_div (hr.lt_of_ne (Ne.symm hz))).mpr hrl
      simpa [quotient,hz] using ENNReal.ofReal_le_ofReal hrat
  apply sup_eq_right.mpr
  exact hp.trans (le_iSup (fun v : {v : Space n // ‖v‖ = 1} =>
    experimentPrice K (hyperObs v.val) (hyperTarget v.val) 0) ⟨u,hu⟩)

theorem linear_optimal_iff (hK : IsCompact K) (hne : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (hstar : StarConvex ℝ 0 K) :
    (∀ (m : ℕ) (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] ℝ) (ε : ℝ≥0),
      ∃ L : Space m →L[ℝ] ℝ, Bounds K O T ε L (risk K O T ε)) ↔
    halfDiff K = convexHull ℝ K := by
  constructor
  · intro hop
    have hi := dilation_of_hyper hK hne hsym hstar (b := 1) le_rfl (by
      intro u hu
      let O := hyperObs u
      let T := hyperTarget u
      obtain ⟨L,hL⟩ := hop n O T 0
      have hle : linearRisk K O T 0 ≤ risk K O T 0 :=
        csInf_le (show BddBelow {r | ∃ A : Space n →L[ℝ] ℝ, Bounds K O T 0 A r} from
          ⟨0, fun _ ⟨_,h⟩ => h.1⟩) ⟨L,hL⟩
      rw [linearRisk_eq_ambiguity hK hne hsym le_rfl, risk_eq_ambiguity hK hne le_rfl] at hle
      simpa [O,T] using hle)
    exact Subset.antisymm (halfDiff_subset_hull hsym) (fun x hx => by simpa using hi x hx)
  · intro he m O T ε
    obtain ⟨L,hL⟩ := linearRisk_attained (O := O) (T := T) hK hne ε.property
    rw [linearRisk_eq_ambiguity hK hne hsym ε.property, ← he,
      ← risk_eq_ambiguity hK hne ε.property] at hL
    exact ⟨L,hL⟩

/-- Exact scalar linearization price, including hyperplane tests and existence of
an optimal linear rule for every scalar experiment exactly when the bodies agree. -/
theorem exact_scalar_linearization_price (hK : IsCompact K) (hne : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (hstar : StarConvex ℝ 0 K) :
    allPrice K = exactPrice K ∧ exactPrice K = dilationPrice K ∧
    hyperplanePrice K = dilationPrice K ∧
    ((∀ (m : ℕ) (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] ℝ) (ε : ℝ≥0),
      ∃ L : Space m →L[ℝ] ℝ, Bounds K O T ε L (risk K O T ε)) ↔
      halfDiff K = convexHull ℝ K) := by
  have ea := exactPrice_le_allPrice K
  have ad := allPrice_le_dilation hK hne hsym
  have dh := dilation_le_hyper hK hne hsym hstar
  have he := hyper_le_exact hK hne hsym
  exact ⟨(ad.trans (dh.trans he)).antisymm ea,
    (ea.trans ad).antisymm (dh.trans he), (he.trans (ea.trans ad)).antisymm dh,
    linear_optimal_iff hK hne hsym hstar⟩

end ScalarPrice
