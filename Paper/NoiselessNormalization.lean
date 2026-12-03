import Paper.RankPrices

/-! Invariance of the noiseless experiment under joint amplitude normalization. -/
noncomputable section
namespace Paper
open Set ScalarPrice VectorRisk
open scoped Pointwise ENNReal
variable {n m p : ℕ}

private theorem scaled_rule {K : Set (Space n)} {O : Space n →L[ℝ] Space m}
    {T : Space n →L[ℝ] Space p} {c r : ℝ} (hc : 0<c) {f : Space m → Space p}
    (h : bounds K O T 0 f r) :
    bounds K (c • O) (c • T) 0 (fun y => c • f (c⁻¹ • y)) (c*r) := by
  refine ⟨mul_nonneg hc.le h.1,fun x hx e he => ?_⟩
  have ez : e=0 := norm_le_zero_iff.mp he
  subst e
  have base := h.2 x hx 0 (by simp)
  simp only [add_zero] at base ⊢
  simp only [smul_apply,inv_smul_smul₀ hc.ne',←smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left base hc.le

private theorem scaledInf (D : (Space n →L[ℝ] Space m) → (Space n →L[ℝ] Space p) → Set ℝ)
    (push : ∀ (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) (c : ℝ), 0<c →
      ∀ r ∈ D O T, c*r ∈ D (c • O) (c • T))
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) {c : ℝ} (hc : 0<c) :
    sInf (D (c • O) (c • T)) = c*sInf (D O T) := by
  change _=c • sInf (D O T)
  rw [←Real.sInf_smul_of_nonneg hc.le]
  congr 1
  ext r
  constructor
  · intro hr
    have inv := push (c • O) (c • T) c⁻¹ (inv_pos.mpr hc) r hr
    rw [inv_smul_smul₀ hc.ne',inv_smul_smul₀ hc.ne'] at inv
    exact ⟨_,inv,mul_inv_cancel_left₀ hc.ne' r⟩
  · rintro ⟨r,hr,rfl⟩
    exact push O T c hc r hr

theorem noiseless_risks_scale (K : Set (Space n)) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space p) {c : ℝ} (hc : 0<c) :
    risk K (c • O) (c • T) 0 = c*risk K O T 0 ∧
    linearRisk K (c • O) (c • T) 0 = c*linearRisk K O T 0 := by
  constructor
  · apply scaledInf (fun O T => {r | ∃ f : Space m → Space p, Measurable f ∧ bounds K O T 0 f r}) _ O T hc
    rintro O T u hu r ⟨f,hf,h⟩
    exact ⟨_,(hf.comp (measurable_id.const_smul u⁻¹)).const_smul u,scaled_rule hu h⟩
  · apply scaledInf (fun O T => {r | ∃ L : Space m →L[ℝ] Space p, bounds K O T 0 L r}) _ O T hc
    rintro O T u hu r ⟨L,h⟩
    refine ⟨L,?_⟩
    simpa only [map_smul,smul_inv_smul₀ hu.ne'] using scaled_rule hu h

theorem normalizedPrice_zero_eq (K : Set (Space n)) :
    normalizedPrice m p K 0 = noiselessPrice m p K := by
  apply le_antisymm
  · exact iSup_le fun O => iSup_le fun T => le_iSup_of_le O.val (le_iSup_of_le T.val le_rfl)
  · apply iSup_le; intro O; apply iSup_le; intro T
    let b := max 1 (max ‖O‖ ‖T‖)
    have hp : 0<b := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have normed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) (hx : ‖x‖≤b) : ‖b⁻¹ • x‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),←div_eq_inv_mul,div_le_iff₀ hp,one_mul]
      exact hx
    let O' : {L : Space n →L[ℝ] Space m // ‖L‖≤1} := ⟨b⁻¹ • O,normed _ ((le_max_left ..).trans (le_max_right ..))⟩
    let T' : {L : Space n →L[ℝ] Space p // ‖L‖≤1} := ⟨b⁻¹ • T,normed _ ((le_max_right ..).trans (le_max_right ..))⟩
    apply le_iSup_of_le O'; apply le_iSup_of_le T'
    obtain ⟨r,l⟩ := noiseless_risks_scale K O T (inv_pos.mpr hp)
    change quotient _ _ ≤ quotient (linearRisk K (b⁻¹ • O) (b⁻¹ • T) 0) (risk K (b⁻¹ • O) (b⁻¹ • T) 0)
    rw [l,r]
    simp [quotient,inv_ne_zero hp.ne',mul_div_mul_left _ _ (inv_ne_zero hp.ne')]

/-- The zero target realizes the default price one, even at zero radius. -/
theorem one_le_vector_prices (K : Set (Space n)) (ε : ℝ) :
    1≤noiselessPrice m p K ∧ 1≤normalizedPrice m p K ε := by
  have zero (O : Space n →L[ℝ] Space m) (η : ℝ) :
      quotient (linearRisk K O (0 : Space n →L[ℝ] Space p) η) (risk K O (0 : Space n →L[ℝ] Space p) η)=1 := by
    let L : Space m →L[ℝ] Space p := 0
    have b : bounds K O (0 : Space n →L[ℝ] Space p) η L 0 := ⟨le_rfl,by simp [L]⟩
    have l : linearRisk K O (0 : Space n →L[ℝ] Space p) η=0 := le_antisymm
      (csInf_le (s:={r | ∃ f : Space m →L[ℝ] Space p, bounds K O 0 η f r}) ⟨0,fun _ ⟨_,h⟩ => h.1⟩ ⟨L,b⟩)
      (Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1))
    have r : risk K O (0 : Space n →L[ℝ] Space p) η=0 := le_antisymm
      (csInf_le (s:={r | ∃ f : Space m → Space p, Measurable f ∧ bounds K O 0 η f r}) ⟨0,fun _ ⟨_,_,h⟩ => h.1⟩
        ⟨L,L.continuous.measurable,b⟩) (Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1))
    simp [l,r,quotient]
  constructor
  · apply le_iSup_of_le (0 : Space n →L[ℝ] Space m); apply le_iSup_of_le (0 : Space n →L[ℝ] Space p)
    exact (zero 0 0).ge
  · apply le_iSup_of_le (⟨0,by simp⟩ : {L : Space n →L[ℝ] Space m // ‖L‖≤1})
    apply le_iSup_of_le (⟨0,by simp⟩ : {L : Space n →L[ℝ] Space p // ‖L‖≤1})
    exact (zero 0 ε).ge
end Paper
