import Paper.PricePadding
import Paper.NoiselessNormalization
import Paper.CubeExperiment
import Paper.UnrestrictedDimension
import Paper.SpectralPrices

/-! The actual fixed-noise lower experiment and finite-rank dimension choice. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice Real SpectralRecovery
open scoped ENNReal
variable {n m p s : ℕ}

theorem normalized_cube_ratio {K : Set (Space n)} (compact : IsCompact K) (hs : 0<s)
    {c ε b : ℝ} (hc : 0<c) (hc₁ : c≤1) (he : 0≤ε) (Q : Space n →L[ℝ] Space (3^s))
    (inside : cube _ c⊆Q '' K) (outside : Q '' K⊆cube _ 1) (budget : ε*‖Q‖≤b) :
    let j := √(2*(s:ℝ)/(s+1:ℝ))
    ENNReal.ofReal ((c/2)*sphericalConstant s/(j*(1+b))) ≤ normalizedPrice (3^s-s) s K ε := by
  intro j
  have dimEq : ⌈(1+2/(1:ℝ))^s⌉₊=3^s := by
    norm_num only [div_one,show (1:ℝ)+2=3 by norm_num]; exact_mod_cast Nat.ceil_natCast (3^s)
  have expmt := @recovery_from_cube_image (Space n) _ _ _ K compact s hs 1 c zero_lt_one le_rfl hc hc₁
  rw [dimEq] at expmt
  obtain ⟨O,T,no,_,nt,_,error⟩ := expmt Q inside outside
  obtain ⟨pos,lower⟩ := error ε he
  have jp : 0<j := by dsimp [j]; positivity
  have num : 0≤c/2*sphericalConstant s := mul_nonneg (by positivity) (sphericalConstant_pos hs).le
  have step : (c/2)*sphericalConstant s/(j*(1+b)) ≤ VectorRisk.linearRisk K O T ε/VectorRisk.risk K O T ε := by
    apply le_trans _ lower
    rw [show c*(1-(1:ℝ)^2/2)=c/2 by ring]
    exact div_le_div_of_nonneg_left num (mul_pos jp (by positivity)) (mul_le_mul_of_nonneg_left (by linarith) jp.le)
  apply (ENNReal.ofReal_le_ofReal step).trans
  apply le_iSup_of_le (⟨O,no.le⟩ : {L : Space n →L[ℝ] Space (3^s-s) // ‖L‖≤1})
  apply le_iSup_of_le (⟨T,nt.le⟩ : {L : Space n →L[ℝ] Space s // ‖L‖≤1})
  simp [quotient,pos.ne']

theorem normalized_dimension_lower {K : Set (Space n)} (compact : IsCompact K)
    {c q ε : ℝ} (hc : 0<c) (hc₁ : c≤1) (hp : 0<p) (hq : 1≤q) (he : 0≤ε)
    (images : ∀ d : ℕ, 0<d → 128*(2:ℝ)^d+6≤q → ∃ Q : Space n →L[ℝ] Space d,
      cube d c⊆Q '' K ∧ Q '' K⊆cube d 1 ∧ ε*‖Q‖≤1) :
    ENNReal.ofReal (c/(4*√(8*π))*√(min (min (p:ℝ) (1+log ((m:ℝ)+1))) (growth q))) ≤ normalizedPrice m p K ε := by
  let b := min (min (p:ℝ) (1+log ((m:ℝ)+1))) (growth q)
  have cheap (h : b≤4) : ENNReal.ofReal (c/(4*√(8*π))*√b) ≤ normalizedPrice m p K ε := by
    apply le_trans _ (one_le_vector_prices (m:=m) (p:=p) K ε).2
    rw [←ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
    have ub : √b≤2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
    have den : 1≤√(8*π) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_three])
    calc _ ≤ c/(4*√(8*π))*2 := mul_le_mul_of_nonneg_left ub (by positivity)
         _ ≤ _ := by rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
  by_cases hspec : 1030≤q
  · by_cases rank : 2≤m
    · obtain ⟨hs,sp,sm,th,low⟩ := OptimalRecovery.lower_dimension_inversion hp rank hspec
      let z := OptimalRecovery.selectedDimension p m q
      obtain ⟨Q,inside,outside,bd⟩ := images (3^z) (by positivity) th
      have x := (normalized_cube_ratio compact hs hc hc₁ he Q inside outside bd).trans (normalizedPrice_mono_dims K sm sp ε)
      apply le_trans _ x; apply ENNReal.ofReal_le_ofReal
      let j := √(2*(z:ℝ)/(z+1:ℝ))
      have jp : 0<j := by dsimp [j]; positivity
      have root : √b ≤ √8*√z := by
        rw [←Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by simpa [b,growth,min_assoc,z] using low)
      have step : √z/√π ≤ sphericalConstant z/j := by
        rw [←Real.sqrt_div (Nat.cast_nonneg _)]
        exact (sqrt_le_sqrt ((div_le_div_iff_of_pos_right pi_pos).mpr (by linarith))).trans (sphericalConstant_div_jung_lower hs)
      change c/(4*√(8*π))*√b ≤ (c/2)*sphericalConstant z/(j*(1+1))
      calc _ ≤ c/(4*√(8*π))*(√8*√z) := mul_le_mul_of_nonneg_left root (by positivity)
           _ = (c/4)*(√z/√π) := by rw [Real.sqrt_mul (by norm_num)]; field_simp
           _ ≤ (c/4)*(sphericalConstant z/j) := mul_le_mul_of_nonneg_left step (by positivity)
           _ = _ := by ring
    · apply cheap
      have z : (m:ℝ)≤1 := by exact_mod_cast (show m≤1 by omega)
      have h := log_le_log (show 0<(m:ℝ)+1 by positivity) (show (m:ℝ)+1≤2 by linarith)
      exact ((min_le_left ..).trans (min_le_right ..)).trans (by linarith [log_two_lt_d9])
  · exact cheap ((min_le_right ..).trans (OptimalRecovery.small_spectral_log hq (le_of_not_ge hspec)))
end Paper.CubeRecovery
