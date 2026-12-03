import Paper.KLEffectiveRank
import Paper.KLMedianTail
import Paper.KLTailMoments

/-! Consequences of the two quantitative Gaussian estimates used by
Koltchinskii–Lounici. The expectation and median-deviation bounds are explicit
hypotheses here. The zero-population case does not require either estimate. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Set
attribute [local instance 2000] dualTopology operatorTopology

def fourTerms (n : ℕ) (r t : ℝ) :=
  max (max (√(r/n)) (r/n)) (max (√(t/n)) (t/n))

theorem confidence_time {α : ℝ} (positive : 0 < α) :
    exp (-(max 1 (-log α))) ≤ α := by
  calc _ ≤ exp (log α) := exp_le_exp.mpr (by linarith only [le_max_right (1:ℝ) (-log α)])
       _ = α := exp_log positive

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]

/-- For nonzero population, the two estimates (Theorems 4 and 6) imply both
claims of Corollary 2 for the actual empirical operator. The displayed
constant is uniform whenever their two constants are uniform. -/
theorem corollary_two_of_mean_and_median (μ : Measure E) [IsGaussian μ]
    (centered : ∫ x, x ∂μ = 0) (nonzero : population μ ≠ 0)
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P)
    {a b M : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hm : 0 ≤ M) :
    let s := ‖population μ‖
    let r := effectiveRank μ
    let Y := fun ω => ‖empirical (fun i => X i ω) - population μ‖
    let K := 4*a+b+b^2
    1/2 ≤ P.real {ω | M ≤ Y ω} →
    (∫ ω, Y ω ∂P) ≤ a*s*max (√(r/n)) (r/n) →
    (∀ t ≥ 1, 1-exp (-t) ≤ P.real {ω | |Y ω-M| ≤
      b * max (s*max (√(t/n)) (t/n)) (√s*√M*√(t/n))}) →
    (∀ t ≥ 1, 1-exp (-t) ≤ P.real {ω | Y ω ≤ K*s*fourTerms n r t}) ∧
    (∀ p : ℝ, 1 ≤ p → Integrable (fun ω => (Y ω)^p) P ∧
      (∫ ω, (Y ω)^p ∂P)^(1/p) ≤ (KLTailMoments.rankFactor (2/π) *
        ((exp 1*p)*Gamma p)^(1/p)) * (K*s) * max (√(r/n)) (r/n)) := by
  intro s r Y K median mean dev
  have hi : Integrable Y P :=
    ((integrable_empirical μ (IsGaussian.memLp_two_id (μ:=μ)) X law).sub
      (integrable_const (population μ))).norm
  have ny : 0 ≤ᵐ[P] Y := ae_of_all _ fun ω =>
    (empirical (fun i => X i ω) - population μ).opNorm_nonneg
  have hs : 0 < s := by
    by_contra! h
    apply nonzero
    ext u
    exact norm_le_zero_iff.mp (((population μ).le_opNorm u).trans
      (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)))
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk : 0 < K := by dsimp [K]; positivity
  have tail := four_term_tail_of_mean_and_median P hi ny hs.le hN hm ha.le hb median mean dev
  refine ⟨tail, fun p hp => ?_⟩
  apply KLTailMoments.moment_of_four_term_tail hi.aemeasurable ny (mul_pos hk hs)
    (show 0 < 2/π by positivity) (effectiveRank_lower μ centered nonzero) hN _ hp
  intro t ht
  let z := K*s*fourTerms n r t
  have measurable : NullMeasurableSet {ω | Y ω ≤ z} P :=
    nullMeasurableSet_le hi.aemeasurable aemeasurable_const
  have complement := measureReal_add_measureReal_compl₀ (μ:=P) measurable
  rw [probReal_univ, show {ω | Y ω ≤ z}ᶜ = {ω | z < Y ω} by ext; simp] at complement
  change P.real {ω | z < Y ω} ≤ exp (-t)
  linarith only [complement, show 1-exp (-t) ≤ P.real {ω | Y ω ≤ z} from tail t ht]

end Paper.KLCovariance
