import Paper.NoiseWindowBound
import Paper.NoiselessNormalization

/-! Upper estimates for the prescribed-noise price at every observation rank. -/
noncomputable section
namespace Paper.NoiseWindow
open ScalarPrice Set ExactLifts SpectralRecovery GaussianClip Threshold Real
open scoped ENNReal
variable {n r s t w m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

def parameter (η δ M : ℝ) (B : Mat t r) (ρ : Fin w ↪ Fin t) :=
  if η=0 then modelParameter δ M B else if 1≤η then 1 else modelParameter δ M (B.submatrix ρ id)

theorem normalized_upper (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i,idx (.inl i)≤k) (ht : ∀ j,k < idx (.inr j))
    {δ M η : ℝ} (hd : 0≤δ) (hm : 0≤M) (hη : 0≤η) (hp : 0<p)
    (ι : Fin t ↪ Fin s) (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ)
    (ρ : Fin w ↪ Fin t) (window : 0<η → η<1 → ∀ j, j∈range ρ ↔ a k-a (idx (.inr (ι j))) ≤ δ*(1+η⁻¹)) :
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let q := parameter η δ M B ρ
    let K := covarianceClass A k δ M
    normalizedPrice m p K (η*M) ≤ ENNReal.ofReal ((priceConstant+1)*√(min (min (p:ℝ) (1+log ((m:ℝ)+1))) (growth q))) := by
  intro B q K
  let b := min (p:ℝ) (1+log ((m:ℝ)+1))
  let Kc := priceConstant+1
  have hc : 12≤priceConstant := le_max_left ..
  have cn : 0≤Kc := by dsimp [Kc]; linarith
  have bpos : 1≤b := le_min (by exact_mod_cast hp) (by
    have h : 0≤log ((m:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    linarith)
  have above {q' : ℝ} (eq : q=q') (old : modelParameter δ M B=q') :
      normalizedPrice m p K (η*M) ≤ ENNReal.ofReal (Kc*√(min b (growth q))) := by
    have h := (normalizedPrice_le_allNoisePrice (m:=m) (p:=p) K (mul_nonneg hη hm)).trans
      (allNoisePrice_upper hA hf k idx hh ht hd hm ι deep hp)
    rw [←eq] at old
    change _≤ENNReal.ofReal (priceConstant*√(min b (growth (modelParameter δ M B)))) at h
    rw [old] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp [Kc]; linarith) (sqrt_nonneg _)))
  by_cases h0 : η=0
  · exact above (if_pos h0) rfl
  by_cases high : 1≤η
  · have eq : q=1 := by simp [q,parameter,h0,high]
    rw [normalizedPrice_eq_one_high_noise hA hd hm high,eq,←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (by linarith) ((le_sqrt (by norm_num)
      (zero_le_one.trans (le_min bpos (growth_one_le le_rfl)))).mpr (by simpa using le_min bpos (growth_one_le le_rfl)))
  have pos : 0<η := lt_of_le_of_ne hη (Ne.symm h0)
  have qeq : q=modelParameter δ M (B.submatrix ρ id) := by simp [q,parameter,h0,high]
  by_cases valid : 0<δ ∧ 0<M
  · obtain ⟨dp,mp⟩ := valid
    have lower : 1≤q := by
      rw [qeq]; by_cases hw : 0<w
      · rw [modelParameter,if_pos ⟨dp,mp,hw⟩]
        obtain ⟨l,e⟩ := idx.surjective k
        cases l with
        | inr j => exact ((ht j).ne' e).elim
        | inl i =>
          apply one_le_multiplier _ i _ ⟨0,hw⟩
          intro j
          change _/(_+(a (idx (.inl i))-a k))=1
          rw [e,sub_self,add_zero,div_self]
          have hz := (deep (ι (ρ j))).mp (mem_range_self _); linarith
      · simp [modelParameter,hw]
    have gr := growth_one_le lower
    have root : 1≤√(growth q) := (le_sqrt (by norm_num) (zero_le_one.trans gr)).mpr (by simpa using gr)
    have fs : normalizedPrice m p K (η*M) ≤ ENNReal.ofReal (Kc*√(growth q)) := by
      apply iSup_le; intro O; apply iSup_le; intro T
      have R : 0≤VectorRisk.risk K O.val T.val (η*M) := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
      have L : 0≤VectorRisk.linearRisk K O.val T.val (η*M) := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
      apply (quotient_le_iff L R (one_le_mul_of_one_le_of_one_le (by dsimp [Kc]; linarith) root)).mpr
      have h := window_risk hA hf k idx hh ht dp mp pos ι deep ρ (window pos (lt_of_not_ge high)) O.val T.val O.property
      change _≤(2*√5*√(2+(psi (modelParameter δ M (B.submatrix ρ id)))^2)+1)*_ at h
      rw [←qeq] at h
      apply h.trans; apply mul_le_mul_of_nonneg_right _ R
      have bnd := factor_le_growth (ε:=1) lower
      simp only [one_ne_zero,if_false] at bnd
      dsimp [Kc]; nlinarith only [bnd,root]
    have rank := (covariance_prices_rank_bound (m:=m) hA hf k hd hm hp).2.2 η hη
    have fr : normalizedPrice m p K (η*M) ≤ ENNReal.ofReal (Kc*√b) := by
      apply rank.trans; apply ENNReal.ofReal_le_ofReal
      rcases le_total (p:ℝ) (1+log ((m:ℝ)+1)) with h|h
      · rw [show b=(p:ℝ) from min_eq_left h]; exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0:ℝ)≤3)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [Kc]; linarith) (sqrt_nonneg _))
      · rw [show b=_ from min_eq_right h]
        calc _ ≤ 3*(4*√(1+log ((m:ℝ)+1))) := mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)
             _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp [Kc]; linarith) (sqrt_nonneg _)
    rcases le_total b (growth q) with h|h
    · simpa only [←show b=min (p:ℝ) (1+log ((m:ℝ)+1)) from rfl,min_eq_left h] using fr
    · simpa only [←show b=min (p:ℝ) (1+log ((m:ℝ)+1)) from rfl,min_eq_right h] using fs
  · have old : modelParameter δ M B=1 := if_neg (fun h => valid ⟨h.1,h.2.1⟩)
    exact above (qeq.trans (if_neg (fun h => valid ⟨h.1,h.2.1⟩))) old
end Paper.NoiseWindow
