import Paper.KLConsequences

/-! Obtaining the full real-moment claim from the covariance tail, including
the point-mass Gaussian when the population covariance vanishes. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Set
attribute [local instance 2000] dualTopology operatorTopology
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω] {n : ℕ}

def momentFactor (p : ℝ) : ℝ := KLTailMoments.rankFactor (2/π) * ((exp 1*p)*Gamma p)^(1/p)

theorem zero_population_good (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E)
    [IsGaussian μ] (cent : ∫ x, x ∂μ = 0) (zero : population μ = 0)
    (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | ‖empirical (fun i => X i ω)-population μ‖ ≤ b} = 1 := by
  have h := empirical_ae_eq_of_population_zero μ cent zero X law
  have ae : ∀ᵐ ω ∂P, ‖empirical (fun i => X i ω)-population μ‖ ≤ b := by
    filter_upwards [h] with ω eq
    change empirical _ = population μ at eq
    rw [eq, show population μ-population μ = 0 by ext u; simp, ContinuousLinearMap.opNorm_zero]
    exact hb
  change (P _).toReal = 1
  rw [measure_congr (ae_eq_univ.mpr ae), measure_univ, ENNReal.toReal_one]

theorem covariance_moments_of_tail (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsGaussian μ] (cent : ∫ x, x ∂μ = 0) (hn : 0 < n)
    (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) {K : ℝ} (hK : 0 < K) :
    let Y := fun ω => ‖empirical (fun i => X i ω)-population μ‖
    let s := ‖population μ‖
    let r := effectiveRank μ
    (∀ t ≥ 1, 1-exp (-t) ≤ P.real {ω | Y ω ≤ K*s*fourTerms n r t}) →
    ∀ p : ℝ, 1 ≤ p → Integrable (fun ω => (Y ω)^p) P ∧
      (∫ ω, (Y ω)^p ∂P)^(1/p) ≤ momentFactor p*(K*s)*max (√(r/n)) (r/n) := by
  intro Y s r tail p hp
  have hi : Integrable Y P := ((integrable_empirical μ IsGaussian.memLp_two_id X law).sub
    (integrable_const (population μ))).norm
  have y0 (ω) : 0 ≤ Y ω := (empirical (fun i => X i ω) - population μ).opNorm_nonneg
  by_cases zero : population μ = 0
  · have ae := empirical_ae_eq_of_population_zero μ cent zero X law
    have pp : 0 < p := by linarith
    have vanished : (fun ω => (Y ω)^p) =ᵐ[P] (fun _ => (0:ℝ)) := by
      filter_upwards [ae] with ω eq
      change empirical _ = population μ at eq
      change ‖empirical _-population μ‖^p = 0
      rw [eq, show population μ-population μ = 0 by ext u; simp, ContinuousLinearMap.opNorm_zero,
        Real.zero_rpow pp.ne']
    refine ⟨(integrable_const (0:ℝ)).congr vanished.symm, ?_⟩
    rw [integral_congr_ae vanished]
    have sn : s = 0 := by dsimp [s]; rw [zero, ContinuousLinearMap.opNorm_zero]
    rw [integral_zero, Real.zero_rpow (one_div_pos.mpr pp).ne', sn]
    simp
  · have hs : 0 < s := by
      by_contra! nh
      exact zero (((population μ).opNorm_zero_iff).mp (le_antisymm nh (population μ).opNorm_nonneg))
    apply KLTailMoments.moment_of_four_term_tail hi.aemeasurable (ae_of_all _ y0) (mul_pos hK hs)
      (by positivity : 0 < 2/π) (effectiveRank_lower μ cent zero) (by exact_mod_cast hn) _ hp
    intro t ht
    let b := K*s*fourTerms n r t
    have plus := measureReal_add_measureReal_compl₀ (μ:=P)
      (nullMeasurableSet_le hi.aemeasurable (aemeasurable_const (b:=b)))
    rw [probReal_univ, show {ω | Y ω ≤ b}ᶜ = {ω | b < Y ω} by ext; simp] at plus
    change P.real {ω | b < Y ω} ≤ exp (-t)
    linarith only [plus, show 1-exp (-t) ≤ P.real {ω | Y ω ≤ b} from tail t ht]

end Paper.KLCovariance
