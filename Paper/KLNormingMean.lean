import Paper.KLChevetExpectation
import Paper.KLNorming
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The expected full operator norm from the same finite-test estimate by
dominated convergence, without taking a supremum over the Banach dual in
the probability space. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
attribute [local instance 2000] dualTopology operatorTopology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[reducible] local instance (priority := 2000) : ContinuousENorm (StrongDual ℝ E →L[ℝ] E) :=
  @SeminormedAddGroup.toContinuousENorm _
    (inferInstance : NormedAddCommGroup (StrongDual ℝ E →L[ℝ] E)).toSeminormedAddCommGroup.toSeminormedAddGroup

private theorem prefix_mean_limit {f : ℕ → StrongDual ℝ E} (unit : ∀ k, ‖f k‖ ≤ 1)
    (norming : ∀ (x : E) (b : ℝ), (∀ i, |f i x| ≤ b) → ‖x‖ ≤ b)
    (A : StrongDual ℝ E →L[ℝ] E) (sym : ∀ u v : StrongDual ℝ E, u (A v) = v (A u)) :
    let V (k : ℕ) := ‖entries (fun j : Fin (k+1) => f j.val) A‖
    (∀ k, V k ≤ ‖A‖) ∧ Tendsto V atTop (𝓝 ‖A‖) := by
  intro V
  have ua := (symmetric_norm_le_iff unit norming A sym A.opNorm_nonneg).mp le_rfl
  have bnd (k : ℕ) : V k ≤ ‖A‖ := by
    apply (pi_norm_le_iff_of_nonneg A.opNorm_nonneg).mpr
    intro i
    exact (pi_norm_le_iff_of_nonneg A.opNorm_nonneg).mpr (fun j => ua j.1 i.1)
  refine ⟨bnd,tendsto_order.mpr ⟨?_,fun b hb => Eventually.of_forall (fun k => (bnd k).trans_lt hb)⟩⟩
  intro b hb
  by_cases h : 0 ≤ b
  · have no := mt (symmetric_norm_le_iff unit norming A sym h).mpr hb.not_ge
    push Not at no
    obtain ⟨i,j,hij⟩ := no
    filter_upwards [eventually_ge_atTop (max i j)] with k hk
    let ii : Fin (k+1) := ⟨i,by omega⟩
    let jj : Fin (k+1) := ⟨j,by omega⟩
    let B := entries (fun l : Fin (k+1) => f l.val) A
    exact hij.trans_le ((norm_le_pi_norm (B jj) ii).trans (norm_le_pi_norm B jj))
  · exact Eventually.of_forall fun k => (lt_of_not_ge h).trans_le (norm_nonneg _)

private theorem mean_of_dominated_prefix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ) (Y : Ω → ℝ) (hi : Integrable Y P)
    (meas : ∀ k, AEStronglyMeasurable (F k) P)
    (positive : ∀ k ω, 0 ≤ F k ω)
    (lim : ∀ ω, (∀ k, F k ω ≤ Y ω) ∧ Tendsto (fun k => F k ω) atTop (𝓝 (Y ω)))
    {b : ℝ} (bounds : ∀ k, (∫ ω, F k ω ∂P) ≤ b) : (∫ ω, Y ω ∂P) ≤ b := by
  have st := tendsto_integral_of_dominated_convergence Y meas hi (fun k => ae_of_all _ fun ω =>
    (show ‖F k ω‖ ≤ Y ω by rw [Real.norm_eq_abs,abs_of_nonneg (positive k ω)]; exact (lim ω).1 k))
    (ae_of_all _ fun ω => (lim ω).2)
  exact le_of_tendsto st (Eventually.of_forall bounds)

theorem operator_expectation_le {n : ℕ} (hn : 0 < n)
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsGaussian μ] (center : ∫ x, x ∂μ = 0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P) :
    (∫ ω, ‖empirical (fun i => X i ω)-population μ‖ ∂P) ≤
      16*((∫ x, ‖x‖ ∂μ)*√(‖population μ‖/n)+(∫ x, ‖x‖ ∂μ)^2/n) := by
  obtain ⟨f,unit,norming⟩ := exists_norming_sequence (E:=E)
  let U (k) (j : Fin (k+1)) := f j.val
  let A (ω : Ω) := empirical (fun i => X i ω)-population μ
  have hi : Integrable (fun ω => ‖A ω‖) P :=
    ((integrable_empirical μ IsGaussian.memLp_two_id X law).sub (integrable_const (population μ))).norm
  have sym (ω) (u v : StrongDual ℝ E) : u (A ω v) = v (A ω u) := by
    simp [A,empirical_apply,pairing_population μ center,covarianceBilinDual_comm (μ:=μ) u v,
      mul_comm (u _) (v _)]
  have limit (ω) := prefix_mean_limit unit norming (A ω) (sym ω)
  let F := fun k (x : Fin n → E) => ‖entries (U k) (empirical x)-entries (U k) (population μ)‖
  have cont (k) : Continuous (F k) :=
    (((entries (U k)).continuous.comp continuous_empirical).sub continuous_const).norm
  have eq (k) (x : Fin n → E) : F k x = ‖entries (U k) (empirical x - population μ)‖ :=
    congrArg norm ((entries (U k)).map_sub (empirical x) (population μ)).symm
  let sample := fun ω i => X i ω
  have ms : AEMeasurable sample P := (ind.hasLaw_pi law).aemeasurable
  apply mean_of_dominated_prefix P (fun k ω => F k (sample ω)) (fun ω => ‖A ω‖) hi
    (fun k => ((cont k).measurable.comp_aemeasurable ms).aestronglyMeasurable)
    (fun k ω => norm_nonneg _) ?_ ?_
  · intro ω
    simpa only [eq] using limit ω
  intro k
  have move := (ind.hasLaw_pi law).integral_comp (cont k).aestronglyMeasurable
  change (∫ ω, F k (sample ω) ∂P) = _ at move
  rw [move]
  simp_rw [eq]
  exact finite_expectation_le μ center hn (Nat.succ_pos k) (U k) (fun j => unit j.val)

end Paper.KLCovariance
