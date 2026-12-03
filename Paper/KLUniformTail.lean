import Paper.KLProjectedTail
import Paper.KLNorming
import Mathlib.Probability.IdentDistrib

/-! The finite-family expectation bound yields a single tail event in the
operator norm of the original Banach space. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Set
attribute [local instance 2000] dualTopology operatorTopology
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω] {n d : ℕ}

def entryNorm (μ : Measure E) (u : Fin d → StrongDual ℝ E) (xs : Fin n → E) : ℝ :=
  ‖fun i j => u j ((empirical xs - population μ) (u i))‖

private theorem continuous_norm_sub_const {S G : Type*} [TopologicalSpace S] [NormedAddCommGroup G]
    {F : S → G} (h : Continuous F) (C : G) : Continuous (fun x => ‖F x-C‖) :=
  (h.sub continuous_const).norm

theorem entryNorm_block_identDistrib (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsGaussian μ] (cent : ∫ x, x ∂μ = 0)
    (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P)
    (u : Fin d → StrongDual ℝ E) :
    IdentDistrib (fun ω => entryNorm μ u (fun i => X i ω))
      (blockError (testSupSqrt μ u) (population (μ.map (ContinuousLinearMap.pi u))))
      P (stdGaussian (GaussianBlock n d)) := by
  let C := population (μ.map (ContinuousLinearMap.pi u))
  let γ := stdGaussian (GaussianBlock n d)
  let G := fun (g : GaussianBlock n d) i => testSqrt μ u (blockRows g i)
  let F := fun (y : Fin n → TestSpace d) => ‖empirical (fun i => (y i).ofLp)-C‖
  have hm : Measurable F := by
    apply Continuous.measurable
    have hc : Continuous (fun (y : Fin n → TestSpace d) i => (y i).ofLp) :=
      continuous_pi fun i => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.comp
        (continuous_apply i)
    exact continuous_norm_sub_const (continuous_empirical.comp hc) C
  have Gm : HasLaw G (γ.map G) γ := ⟨by dsimp [G]; fun_prop, rfl⟩
  have h := ((testArray_block_law P μ cent X law ind u).identDistrib Gm).comp hm
  have eq (ω) : F (fun k => testVector u (X k ω)) = entryNorm μ u (fun i => X i ω) :=
    projected_error_norm μ cent u _
  have eg (g : GaussianBlock n d) : F (G g) = blockError (testSupSqrt μ u) C g := rfl
  simpa only [Function.comp_def, eq, eg] using h

theorem operator_tail_of_entry_means (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsGaussian μ] (cent : ∫ x, x ∂μ = 0) (spos : 0 < ‖population μ‖)
    (hn : 0 < n) (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P)
    {a : ℝ} (ha : 0 ≤ a)
    (avg : ∀ d (u : Fin d → StrongDual ℝ E), (∀ i, ‖u i‖ ≤ 1) →
      (∫ ω, entryNorm μ u (fun i => X i ω) ∂P) ≤ a*((∫ x, ‖x‖ ∂μ)*√(‖population μ‖/n)
        + (∫ x, ‖x‖ ∂μ)^2/n)) {t : ℝ} (ht : 1 ≤ t) :
    1-exp (-t) ≤ P.real {ω | ‖empirical (fun i => X i ω)-population μ‖ ≤
        (4*a+12)*‖population μ‖*fourTerms n (effectiveRank μ) t} := by
  let b := (4*a+12)*‖population μ‖*fourTerms n (effectiveRank μ) t
  have b0 : 0 ≤ b := by
    dsimp [b, fourTerms]
    exact mul_nonneg (mul_nonneg (by linarith) spos.le) ((sqrt_nonneg _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  apply covariance_event_of_finite_tests μ cent P X law b0
  intro d u unit
  let Y := fun ω => entryNorm μ u (fun i => X i ω)
  have distrib := entryNorm_block_identDistrib P μ cent X law ind u
  have mean := avg d u unit
  rw [distrib.integral_eq] at mean
  have good := projected_good_of_mean μ cent spos hn u unit ha ht mean
  have eq := congrArg ENNReal.toReal (distrib.measure_mem_eq (measurableSet_Iic (a:=b)))
  have gy : 1-exp (-t) ≤ P.real {ω | Y ω ≤ b} := good.trans_eq eq.symm
  apply gy.trans (measureReal_mono _)
  intro ω h i j
  have hi := (norm_le_pi_norm (fun j => u j ((empirical (fun k => X k ω)-population μ) (u i))) j).trans
    (norm_le_pi_norm (fun i j => u j ((empirical (fun k => X k ω)-population μ) (u i))) i)
  have he := testErrors_eval μ cent u (fun k => X k ω) i j
  rw [←he] at hi
  exact hi.trans h

end Paper.KLCovariance
