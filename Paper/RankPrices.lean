import Paper.CodimensionCovariance

/-! The fixed-rank prices (5.1) and (5.2), including the rank-zero convention. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped ENNReal NNReal
variable {n m p : ℕ}

def noiselessPrice (m p : ℕ) (K : Set (Space n)) : ℝ≥0∞ :=
  ⨆ (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p),
    quotient (VectorRisk.linearRisk K O T 0) (VectorRisk.risk K O T 0)

def allNoisePrice (m p : ℕ) (K : Set (Space n)) : ℝ≥0∞ :=
  ⨆ (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) (ε : ℝ≥0),
    quotient (VectorRisk.linearRisk K O T ε) (VectorRisk.risk K O T ε)

theorem noiselessPrice_le_allNoisePrice (K : Set (Space n)) :
    noiselessPrice m p K ≤ allNoisePrice m p K := by
  exact iSup_le fun O => iSup_le fun T => le_iSup_of_le O (le_iSup_of_le T (le_iSup_of_le (0:ℝ≥0) le_rfl))

theorem normalizedPrice_le_allNoisePrice (K : Set (Space n)) {ε : ℝ} (hε : 0≤ε) :
    normalizedPrice m p K ε ≤ allNoisePrice m p K := by
  exact iSup_le fun O => iSup_le fun T => le_iSup_of_le O.val (le_iSup_of_le T.val (le_iSup_of_le (⟨ε,hε⟩:ℝ≥0) le_rfl))

theorem covariance_prices_rank_bound {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
    (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M)
    (hp : 0<p) :
    let K := covarianceClass A k δ M
    let b := 3*min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((m:ℝ)+1)))
    noiselessPrice m p K ≤ allNoisePrice m p K ∧ allNoisePrice m p K ≤ ENNReal.ofReal b ∧
      ∀ η : ℝ, 0≤η → normalizedPrice m p K (η*M) ≤ ENNReal.ofReal b := by
  intro K b
  have hp' : 1 ≤ Real.sqrt p := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hp)
  have hlog := Real.log_nonneg (show (1:ℝ)≤(m:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have hs : 1 ≤ Real.sqrt (1+Real.log ((m:ℝ)+1)) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hb : 1 ≤ b := by
    have h := le_min hp' (show 1 ≤ 4*Real.sqrt (1+Real.log ((m:ℝ)+1)) by linarith)
    dsimp [b]; linarith only [h]
  have all : allNoisePrice m p K ≤ ENNReal.ofReal b := by
    apply iSup_le; intro O; apply iSup_le; intro T; apply iSup_le; intro ε
    have hl : 0≤VectorRisk.linearRisk K O T ε := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
    have hr : 0≤VectorRisk.risk K O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
    apply (quotient_le_iff hl hr hb).mpr
    exact Codimension.covariance_rank_bound hA hf k hd hm ε.property hp O T
  exact ⟨noiselessPrice_le_allNoisePrice K,all,fun _ hη => (normalizedPrice_le_allNoisePrice K (mul_nonneg hη hm)).trans all⟩

theorem zero_observation_prices (K : Set (Space n)) (hc : IsCompact K) (hn : K.Nonempty)
    (hs : ∀ x ∈ K, -x ∈ K) {ε : ℝ} (he : 0≤ε) :
    noiselessPrice 0 p K = 1 ∧ allNoisePrice 0 p K = 1 ∧ normalizedPrice 0 p K ε = 1 := by
  let O₁ := {L : Space n →L[ℝ] Space 0 // ‖L‖≤1}
  let T₁ := {L : Space n →L[ℝ] Space p // ‖L‖≤1}
  have : Nonempty O₁ := ⟨0,by simp⟩
  have : Nonempty T₁ := ⟨0,by simp⟩
  constructor
  · simp [noiselessPrice,no_observations_ratio hc hn hs _ _ le_rfl]
  constructor
  · unfold allNoisePrice
    trans ⨆ (_O : Space n →L[ℝ] Space 0) (_T : Space n →L[ℝ] Space p) (_ε : ℝ≥0), (1:ℝ≥0∞)
    · apply iSup_congr; intro O; apply iSup_congr; intro T; apply iSup_congr; intro e
      exact no_observations_ratio hc hn hs O T e.property
    · simp
  · change (⨆ (O : O₁) (T : T₁), _) = _
    simp [no_observations_ratio hc hn hs _ _ he]
end Paper
