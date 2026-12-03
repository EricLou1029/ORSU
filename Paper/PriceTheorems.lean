import Paper.WindowPriceLower
import Paper.WaveletProjection
import Paper.NoiseWindowPrices
import Paper.CauchyPriceUpper

/-! The fixed-model finite-rank and unrestricted-rank price laws of Section 5. -/
noncomputable section
namespace Paper
open Set ScalarPrice SpectralRecovery ExactLifts Threshold CubeRecovery NoiseWindow Real
open scoped ENNReal Pointwise
variable {n r s t w m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem covariance_noiseless_lower (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) (hp : 0<p) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) :
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let q := modelParameter δ M B
    ENNReal.ofReal (lowerConstant*√(min (min (p:ℝ) (1+log ((m:ℝ)+1))) (growth q))) ≤
      noiselessPrice m p (covarianceClass A k δ M) := by
  have z := normalized_lower_of_midpoints (m:=m) Wavelet.triangular_cube_projection hA hf k idx hh ht hd hm
    (η:=0) le_rfl hp ι deep (Function.Embedding.refl _) (fun h => False.elim ((lt_irrefl _) h))
  simpa only [if_true,if_pos rfl,zero_mul,normalizedPrice_zero_eq] using z

/-- Theorem 5.1. Both absolute comparison constants are independent of the model, dimensions and noise. -/
theorem theorem_5_1 (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M η : ℝ} (hd : 0≤δ) (hm : 0≤M) (he : 0≤η) (hp : 0<p) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (ρ : Fin w ↪ Fin t)
    (window : 0<η → η<1 → ∀ j, j∈range ρ ↔ a k-a (idx (.inr (ι j)))≤δ*(1+η⁻¹)) :
    let K := covarianceClass A k δ M
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let f := fun q => √(min (min (p:ℝ) (1+log ((m:ℝ)+1))) (growth q))
    let q := modelParameter δ M B
    let qη := parameter η δ M B ρ
    0<lowerConstant ∧ 0<priceConstant ∧
      ENNReal.ofReal (lowerConstant*f q) ≤ noiselessPrice m p K ∧
      noiselessPrice m p K ≤ allNoisePrice m p K ∧ allNoisePrice m p K ≤ ENNReal.ofReal (priceConstant*f q) ∧
      ENNReal.ofReal (lowerConstant*f qη) ≤ normalizedPrice m p K (η*M) ∧
      normalizedPrice m p K (η*M) ≤ ENNReal.ofReal ((priceConstant+1)*f qη) ∧
      (m=0 → noiselessPrice m p K=1 ∧ allNoisePrice m p K=1 ∧ normalizedPrice m p K (η*M)=1) ∧
      (1≤η → normalizedPrice m p K (η*M)=1) := by
  intro K B f q qη
  refine ⟨lowerConstant_pos,(by norm_num : (0:ℝ)<12).trans_le (le_max_left ..),
    covariance_noiseless_lower hA hf k idx hh ht hd hm hp ι deep,noiselessPrice_le_allNoisePrice K,
    allNoisePrice_upper hA hf k idx hh ht hd hm ι deep hp,
    normalized_lower_of_midpoints Wavelet.triangular_cube_projection hA hf k idx hh ht hd hm he hp ι deep ρ window,
    normalized_upper hA hf k idx hh ht hd hm he hp ι deep ρ window,?_,fun h => normalizedPrice_eq_one_high_noise hA hd hm h⟩
  rintro rfl
  exact zero_observation_prices K covarianceClass_compact ⟨0,zero_mem_covarianceClass hA hd hm⟩
    (fun _ h => covarianceClass_neg h) (mul_nonneg he hm)

/-- Proposition 5.2 for the supremum over finite observation ranks, including the degenerate spectral parameter. -/
theorem proposition_5_2 (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) (hp : 0<p) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) :
    let K := covarianceClass A k δ M
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let f := √(min (p:ℝ) (growth (modelParameter δ M B)))
    ENNReal.ofReal (lowerConstant*f) ≤ targetNoiselessPrice p K ∧ targetNoiselessPrice p K≤targetAllNoisePrice p K ∧
      targetAllNoisePrice p K ≤ ENNReal.ofReal (priceConstant*f) := by
  intro K B f
  refine ⟨?_,targetNoiselessPrice_le_all K,rankFreePrice_upper hA hf k idx hh ht hd hm ι deep hp⟩
  have z := normalized_rankFree_of_fixed K p 0 (modelParameter δ M B) (fun m => by
    rw [normalizedPrice_zero_eq]
    exact covariance_noiseless_lower hA hf k idx hh ht hd hm hp ι deep)
  simpa only [normalizedPrice_zero_eq,targetNoiselessPrice] using z

/-- Proposition 5.3 with the actual window, the exact high-noise value, and absolute constants. -/
theorem proposition_5_3 (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M η : ℝ} (hd : 0≤δ) (hm : 0≤M) (he : 0≤η) (hp : 0<p) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (ρ : Fin w ↪ Fin t)
    (window : 0<η → η<1 → ∀ j, j∈range ρ ↔ a k-a (idx (.inr (ι j)))≤δ*(1+η⁻¹)) :
    let K := covarianceClass A k δ M
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let q := parameter η δ M B ρ
    let f := √(min (p:ℝ) (growth q))
    let P := ⨆ m : ℕ, normalizedPrice m p K (η*M)
    ENNReal.ofReal (lowerConstant*f) ≤ P ∧ P ≤ ENNReal.ofReal ((priceConstant+1)*f) ∧ (1≤η → P=1) := by
  intro K B q f P
  refine ⟨normalized_rankFree_of_fixed K p _ q (fun _ => normalized_lower_of_midpoints Wavelet.triangular_cube_projection
    hA hf k idx hh ht hd hm he hp ι deep ρ window),?_,?_⟩
  · apply iSup_le; intro m
    apply (normalized_upper (m:=m) hA hf k idx hh ht hd hm he hp ι deep ρ window).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (sqrt_le_sqrt (min_le_min (min_le_left ..) le_rfl))
    have h : 12≤priceConstant := le_max_left ..; linarith
  · intro high
    change (⨆ m : ℕ, normalizedPrice m p (covarianceClass A k δ M) (η*M))=1
    simp [normalizedPrice_eq_one_high_noise hA hd hm high]
end Paper
