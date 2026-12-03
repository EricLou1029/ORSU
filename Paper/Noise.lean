import Paper.FiberRisk
import Paper.Model

noncomputable section
namespace Paper
open Set ScalarPrice
open scoped ENNReal
variable {n m p : ℕ} {K : Set (Space n)} {O : Space n →L[ℝ] Space m}
  {T : Space n →L[ℝ] Space p} {ε : ℝ}

/-- The prior radius and the high-noise result have the same extremizing state.
The conclusion also certifies the zero linear rule. -/
theorem risk_eq_max_when_data_can_vanish (hc : IsCompact K) (hn : K.Nonempty)
    (hs : ∀ x ∈ K, -x ∈ K) (hε : ∀ x ∈ K, ‖O x‖ ≤ ε) :
    ∃ x ∈ K, (∀ z ∈ K, ‖T z‖ ≤ ‖T x‖) ∧
      VectorRisk.risk K O T ε = ‖T x‖ ∧ VectorRisk.linearRisk K O T ε = ‖T x‖ ∧
      VectorRisk.bounds K O T ε (0 : Space m →L[ℝ] Space p) ‖T x‖ := by
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hn T.continuous.norm.continuousOn
  have half : x ∈ halfDiff K := by
    refine ⟨x,hx,-x,hs x hx,?_⟩
    rw [sub_neg_eq_add, ← two_smul ℝ x, smul_smul]
    norm_num
  have lower := VectorRisk.ambiguity_le_vector_risk hc O T half (hε _ hx)
  have zero : VectorRisk.bounds K O T ε (0 : Space m →L[ℝ] Space p) ‖T x‖ := by
    refine ⟨norm_nonneg _, fun z hz _ _ => ?_⟩
    simpa using hmax hz
  have upper : VectorRisk.linearRisk K O T ε ≤ ‖T x‖ :=
    csInf_le (s := {r | ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε L r})
      ⟨0,fun _ ⟨_,h⟩ => h.1⟩ ⟨0,zero⟩
  have cmp := VectorRisk.risk_le_linearRisk (ε := ε) hc O T
  exact ⟨x,hx,fun _ h => hmax h,(cmp.trans upper).antisymm lower,
    upper.antisymm (lower.trans cmp),zero⟩

/-- Section 2, equation (2.4), for a vector-valued target. -/
theorem vector_prior (hc : IsCompact K) (hn : K.Nonempty) (hs : ∀ x ∈ K, -x ∈ K)
    (T : Space n →L[ℝ] Space p) :
    IsGreatest ((fun z => ‖T z‖) '' K)
      (VectorRisk.risk K (0 : Space n →L[ℝ] Space m) T 0) := by
  obtain ⟨x,hx,hm,hr,_⟩ := risk_eq_max_when_data_can_vanish (T := T)
    (O := (0 : Space n →L[ℝ] Space m)) hc hn hs (ε := 0) (by simp)
  rw [hr]
  exact ⟨⟨x,hx,rfl⟩,fun _ ⟨z,hz,e⟩ => e ▸ hm z hz⟩

/-- The normalized experiments of §5 at noise radius ηM, η ≥ 1.
Both risks agree even when the target vanishes. -/
theorem covariance_high_noise {A : Endom n} {k : Fin n} {δ M η : ℝ}
    (hA : A.IsPositive) (hd : 0 ≤ δ) (hm : 0 ≤ M) (hη : 1 ≤ η) (hO : ‖O‖ ≤ 1) :
    VectorRisk.risk (covarianceClass A k δ M) O T (η*M) =
      VectorRisk.linearRisk (covarianceClass A k δ M) O T (η*M) := by
  obtain ⟨_,_,_,h,h',_⟩ := risk_eq_max_when_data_can_vanish (T := T) covarianceClass_compact
    ⟨0,zero_mem_covarianceClass hA hd hm⟩ (fun _ hx => covarianceClass_neg hx)
    (O := O) (ε := η*M) (fun x hx => calc
      ‖O x‖ ≤ ‖O‖*‖x‖ := O.le_opNorm x
      _ ≤ 1*‖x‖ := mul_le_mul_of_nonneg_right hO (norm_nonneg _)
      _ ≤ η*M := by rw [one_mul]; exact hx.1.trans (le_mul_of_one_le_left hm hη))
  exact h.trans h'.symm

/-- Normalized price at the prescribed noise radius, (5.5), with the paper's
conventions for quotients at zero. The argument ε is the radius ηM. -/
def normalizedPrice (m p : ℕ) (K : Set (Space n)) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ O : {L : Space n →L[ℝ] Space m // ‖L‖ ≤ 1},
  ⨆ T : {L : Space n →L[ℝ] Space p // ‖L‖ ≤ 1},
    quotient (VectorRisk.linearRisk K O.val T.val ε) (VectorRisk.risk K O.val T.val ε)

private theorem quotient_self (r : ℝ) : quotient r r = 1 := by
  by_cases hr : r = 0 <;> simp [quotient,hr]

/-- Exact high-noise conclusion in Theorem 5.1 and Proposition 5.3,
for every finite observation rank budget and every target dimension. -/
theorem normalizedPrice_eq_one_high_noise {A : Endom n} {k : Fin n} {δ M η : ℝ}
    (hA : A.IsPositive) (hd : 0 ≤ δ) (hm : 0 ≤ M) (hη : 1 ≤ η) :
    normalizedPrice m p (covarianceClass A k δ M) (η*M) = 1 := by
  let Obs := {L : Space n →L[ℝ] Space m // ‖L‖ ≤ 1}
  let Tgt := {L : Space n →L[ℝ] Space p // ‖L‖ ≤ 1}
  have : Nonempty Obs := ⟨0,by simp⟩
  have : Nonempty Tgt := ⟨0,by simp⟩
  unfold normalizedPrice
  trans ⨆ (_O : Obs) (_T : Tgt), (1 : ℝ≥0∞)
  · apply iSup_congr
    intro O
    apply iSup_congr
    intro T
    rw [covariance_high_noise (T := T.val) hA hd hm hη O.property,quotient_self]
  · simp

/-- The noiseless, fixed-noise and all-noise rank-zero assertions rely on this
pointwise identity for every experiment with zero-dimensional data. -/
theorem no_observations_ratio (hc : IsCompact K) (hn : K.Nonempty) (hs : ∀ x ∈ K, -x ∈ K)
    (O : Space n →L[ℝ] Space 0) (T : Space n →L[ℝ] Space p) {ε : ℝ} (he : 0 ≤ ε) :
    quotient (VectorRisk.linearRisk K O T ε) (VectorRisk.risk K O T ε) = 1 := by
  have hz (x) : O x = 0 := Subsingleton.elim _ _
  obtain ⟨_,_,_,h,h',_⟩ := risk_eq_max_when_data_can_vanish (T := T) hc hn hs (O := O)
    (ε := ε) (by simp [hz,he])
  rw [h,h',quotient_self]

end Paper
