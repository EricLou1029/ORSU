import Paper.KLChevetExpectation
import Paper.KLUniformTail
import Paper.KLCorollaryMoments

/-! Koltchinskii–Lounici, author version, Corollary 2. Both inequalities
are for the empirical covariance from independent centered Gaussian draws.
The constants are absolute in (2.8) and depend only on the moment order in (2.9). -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Set
attribute [local instance 2000] dualTopology operatorTopology
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω] {n : ℕ}

def tailConstant : ℝ := 76

theorem corollary_two (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E)
    [IsGaussian μ] (cent : ∫ x, x ∂μ = 0) (hn : 0 < n) (X : Fin n → Ω → E)
    (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P) :
    let s := ‖population μ‖
    let r := effectiveRank μ
    let Y := fun ω => ‖empirical (fun i => X i ω)-population μ‖
    (∀ t ≥ 1, 1-exp (-t) ≤ P.real {ω | Y ω ≤ tailConstant*s*fourTerms n r t}) ∧
    (∀ p : ℝ, 1 ≤ p → Integrable (fun ω => (Y ω)^p) P ∧
      (∫ ω, (Y ω)^p ∂P)^(1/p) ≤ momentFactor p*(tailConstant*s)*max (√(r/n)) (r/n)) := by
  intro s r Y
  suffices tail : ∀ t ≥ 1, 1-exp (-t) ≤ P.real {ω | Y ω ≤ tailConstant*s*fourTerms n r t} from
    ⟨tail, covariance_moments_of_tail P μ cent hn X law (by norm_num [tailConstant]) tail⟩
  intro t ht
  by_cases zero : population μ = 0
  · have sn : s = 0 := by dsimp [s]; rw [zero, ContinuousLinearMap.opNorm_zero]
    rw [sn, mul_zero, zero_mul, zero_population_good P μ cent zero X law le_rfl]
    linarith only [exp_pos (-t)]
  have spos : 0 < s := lt_of_le_of_ne (population μ).opNorm_nonneg (fun eq =>
    zero ((population μ).opNorm_zero_iff.mp eq.symm))
  have K : (4:ℝ)*16+12 = tailConstant := by norm_num [tailConstant]
  rw [←K]
  apply operator_tail_of_entry_means P μ cent spos hn X law ind (by norm_num : (0:ℝ) ≤ 16) _ ht
  intro d u unit
  let f := entryNorm (n:=n) μ u
  have mf : Continuous f := by
    have eq : f = fun xs => ‖entries u (empirical xs)-entries u (population μ)‖ := by
      funext xs
      rw [←map_sub]
      rfl
    rw [eq]
    exact (((entries u).continuous.comp continuous_empirical).sub continuous_const).norm
  have transfer := (ind.hasLaw_pi law).integral_comp mf.aestronglyMeasurable
  change (∫ ω, (f ∘ (fun ω i => X i ω)) ω ∂P) ≤ _
  rw [transfer]
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · have vanished (xs) : f xs = 0 := by
      change ‖fun i j : Fin 0 => u j ((empirical xs-population μ) (u i))‖ = 0
      rw [Subsingleton.elim (fun i j : Fin 0 => u j ((empirical xs-population μ) (u i))) 0, norm_zero]
    simp_rw [vanished]
    rw [integral_zero]
    positivity
  exact finite_expectation_le μ cent hn hd u unit

end Paper.KLCovariance
