import Paper.PricePadding
import Paper.CubeExperiment
import Paper.UnrestrictedDimension
import Paper.CauchyPriceUpper
import Paper.SpectralPrices

/-! From the quantitative cube image to recovery prices, with explicit dimensions. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice Real SpectralRecovery
open scoped ENNReal NNReal Pointwise
variable {n m p s : ℕ}

theorem net_price_lower {K : Set (Space n)} (compact : IsCompact K) (hs : 0<s)
    {c : ℝ} (hc : 0<c) (hc₁ : c≤1) (Q : Space n →L[ℝ] Space (3^s))
    (inside : cube _ c⊆Q '' K) (outside : Q '' K⊆cube _ 1) :
    ENNReal.ofReal (c/(2*√π)*√s) ≤ noiselessPrice (3^s-s) s K := by
  have dimEq : ⌈(1+2/(1:ℝ))^s⌉₊=3^s := by
    norm_num only [div_one,show (1:ℝ)+2=3 by norm_num]
    exact_mod_cast Nat.ceil_natCast (3^s)
  have expmt := @recovery_from_cube_image (Space n) _ _ _ K compact s hs 1 c zero_lt_one le_rfl hc hc₁
  rw [dimEq] at expmt
  obtain ⟨O,T,_,_,_,_,error⟩ := expmt Q inside outside
  obtain ⟨pos,lower⟩ := error 0 le_rfl
  let j := √(2*(s:ℝ)/(s+1:ℝ))
  have jj : 0<j := by dsimp [j]; positivity
  have g := sphericalConstant_div_jung_lower hs
  have step : √s/√π ≤ sphericalConstant s/j := by
    rw [←Real.sqrt_div (Nat.cast_nonneg _)]
    exact (Real.sqrt_le_sqrt ((div_le_div_iff_of_pos_right pi_pos).mpr (by linarith))).trans g
  have l : c/(2*√π)*√s ≤ VectorRisk.linearRisk K O T 0 / VectorRisk.risk K O T 0 := by
    calc _ = c/2*(√s/√π) := by ring
         _ ≤ c/2*(sphericalConstant s/j) := mul_le_mul_of_nonneg_left step (by positivity)
         _ ≤ _ := by
           norm_num [j,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] at lower ⊢
           exact lower
  have one := ENNReal.ofReal_le_ofReal l
  change ENNReal.ofReal _ ≤ ⨆ (A : Space n →L[ℝ] Space (3^s-s)) (B : Space n →L[ℝ] Space s),
    quotient (VectorRisk.linearRisk K A B 0) (VectorRisk.risk K A B 0)
  apply (le_trans one)
  apply le_iSup_of_le O; apply le_iSup_of_le T
  simp [quotient,pos.ne']

theorem cube_dimension_price {K : Set (Space n)} (compact : IsCompact K) {c q : ℝ}
    (hc : 0<c) (hc₁ : c≤1) (hp : 0<p) (hm : 2≤m) (hq : 1030≤q)
    (images : ∀ d : ℕ, 128*(2:ℝ)^d+6≤q → ∃ Q : Space n →L[ℝ] Space d,
      cube d c⊆Q '' K ∧ Q '' K⊆cube d 1) :
    ENNReal.ofReal (c/(2*√(8*π))*√(min (p:ℝ) (min (1+log ((m:ℝ)+1)) (growth q)))) ≤ noiselessPrice m p K := by
  obtain ⟨hs,sp,sm,threshold,low⟩ := OptimalRecovery.lower_dimension_inversion hp hm hq
  obtain ⟨Q,inside,outside⟩ := images _ threshold
  apply le_trans _ ((net_price_lower compact hs hc hc₁ Q inside outside).trans (noiselessPrice_mono_dims K sm sp))
  apply ENNReal.ofReal_le_ofReal
  have root := Real.sqrt_le_sqrt low
  rw [Real.sqrt_mul (by norm_num)] at root
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤8)]
  calc _ ≤ c/(2*(√8*√π))*(√8*√(OptimalRecovery.selectedDimension p m q)) :=
            mul_le_mul_of_nonneg_left root (by positivity)
       _ = _ := by field_simp

theorem unrestricted_cube_price {K : Set (Space n)} (compact : IsCompact K) (hn : K.Nonempty)
    (sy : ∀ x∈K,-x∈K) {c q : ℝ} (hc : 0<c) (hc₁ : c≤1) (hp : 0<p) (hq : 1≤q)
    (images : ∀ d : ℕ, 128*(2:ℝ)^d+6≤q → ∃ Q : Space n →L[ℝ] Space d,
      cube d c⊆Q '' K ∧ Q '' K⊆cube d 1) :
    ENNReal.ofReal (c/(2*√(8*π))*√(min (p:ℝ) (growth q))) ≤ targetNoiselessPrice p K := by
  by_cases large : 1030≤q
  · obtain ⟨s,hs,sp,threshold,low⟩ := OptimalRecovery.unrestricted_dimension_inversion hp large
    obtain ⟨Q,inside,outside⟩ := images _ threshold
    apply le_trans _ (((net_price_lower compact hs hc hc₁ Q inside outside).trans (noiselessPrice_mono_dims K le_rfl sp)).trans
      (le_iSup (fun m => noiselessPrice m p K) (3^s-s)))
    apply ENNReal.ofReal_le_ofReal
    have root := Real.sqrt_le_sqrt low
    rw [Real.sqrt_mul (by norm_num)] at root
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤8)]
    calc _ ≤ c/(2*(√8*√π))*(√8*√s) := mul_le_mul_of_nonneg_left root (by positivity)
         _ = _ := by field_simp
  · apply le_trans _ (one_le_targetNoiselessPrice compact hn sy)
    rw [←ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    have l : min (p:ℝ) (growth q)≤4 := (min_le_right ..).trans (OptimalRecovery.small_spectral_log hq (le_of_not_ge large))
    have bound : √(min (p:ℝ) (growth q))≤2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    have den : 1≤√(8*π) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_three])
    calc _ ≤ c/(2*√(8*π))*2 := mul_le_mul_of_nonneg_left bound (by positivity)
         _ ≤ _ := by rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith

end Paper.CubeRecovery
