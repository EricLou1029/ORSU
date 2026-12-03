import Paper.KLCovariance
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Countable norming tests for covariance operators on a separable real
Banach space. Only the state space needs to be separable. -/
noncomputable section
namespace Paper.KLCovariance
open TopologicalSpace MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
attribute [local instance 2000] dualTopology operatorTopology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_norming_sequence [SeparableSpace E] :
    ∃ f : ℕ → StrongDual ℝ E, (∀ i, ‖f i‖ ≤ 1) ∧
      ∀ (x : E) (b : ℝ), (∀ i, |f i x| ≤ b) → ‖x‖ ≤ b := by
  let z := denseSeq E
  choose f unit norming using fun i => exists_dual_vector'' ℝ (z i)
  refine ⟨f, unit, ?_⟩
  intro x b bound
  by_contra! h
  obtain ⟨i,close⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) x
    ((‖x‖-b)/3) (by linarith)
  change dist x (z i) < _ at close
  rw [dist_eq_norm] at close
  have eval : |f i (z i-x)| ≤ ‖x-z i‖ :=
    ((f i).le_opNorm _).trans (by
      simpa [norm_sub_rev (z i) x] using (mul_le_mul_of_nonneg_right (unit i) (norm_nonneg (z i-x))))
  have triangle := abs_add_le (f i (z i-x)) (f i x)
  rw [←map_add, sub_add_cancel, norming i] at triangle
  change |(‖z i‖:ℝ)| ≤ _ at triangle
  rw [abs_of_nonneg (norm_nonneg _)] at triangle
  linarith [norm_le_norm_sub_add x (z i), bound i]

/-- A common countable family norms every symmetric operator from the dual
to the space, including a difference of two covariance operators. -/
theorem symmetric_norm_le_iff {f : ℕ → StrongDual ℝ E} (unit : ∀ i, ‖f i‖ ≤ 1)
    (norming : ∀ (x : E) (b : ℝ), (∀ i, |f i x| ≤ b) → ‖x‖ ≤ b)
    (A : StrongDual ℝ E →L[ℝ] E) (symm : ∀ u v : StrongDual ℝ E, u (A v) = v (A u))
    {b : ℝ} (hb : 0 ≤ b) :
    ‖A‖ ≤ b ↔ ∀ i j, |f i (A (f j))| ≤ b := by
  constructor
  · intro h i j
    calc _ ≤ ‖f i‖ * ‖A (f j)‖ := (f i).le_opNorm _
         _ ≤ 1 * (b*1) := mul_le_mul (unit i)
            ((A.le_opNorm _).trans (mul_le_mul h (unit j) (norm_nonneg _) hb))
            (norm_nonneg _) zero_le_one
         _ = b := by ring
  · intro h
    apply A.opNorm_le_bound hb
    intro u
    apply norming
    intro i
    rw [symm]
    calc _ ≤ ‖u‖ * ‖A (f i)‖ := u.le_opNorm _
         _ ≤ ‖u‖ * b := mul_le_mul_of_nonneg_left (norming _ _ (fun j => h j i)) (norm_nonneg _)
         _ = _ := mul_comm _ _

/-- A bound on the probability of each finite set of tests with the same
radius and confidence passes to the operator norm by continuity from above. -/
theorem operator_event_of_finite_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : ℕ → StrongDual ℝ E}
    (unit : ∀ i, ‖f i‖ ≤ 1)
    (norming : ∀ (x : E) (b : ℝ), (∀ i, |f i x| ≤ b) → ‖x‖ ≤ b)
    (A : Ω → StrongDual ℝ E →L[ℝ] E)
    (symm : ∀ ω (u v : StrongDual ℝ E), u (A ω v) = v (A ω u))
    (meas : ∀ i j, AEMeasurable (fun ω => f i (A ω (f j))) P)
    {b q : ℝ} (hb : 0 ≤ b)
    (finite : ∀ k : ℕ, q ≤ P.real {ω | ∀ i < k, ∀ j < k, |f i (A ω (f j))| ≤ b}) :
    q ≤ P.real {ω | ‖A ω‖ ≤ b} := by
  let G (k : ℕ) := {ω | ∀ i < k, ∀ j < k, |f i (A ω (f j))| ≤ b}
  have mg (k) : NullMeasurableSet (G k) P := by
    simp only [G, ofPred_forall]
    exact NullMeasurableSet.iInter fun i => NullMeasurableSet.iInter fun _ =>
      NullMeasurableSet.iInter fun j => NullMeasurableSet.iInter fun _ =>
        nullMeasurableSet_le (meas i j).abs aemeasurable_const
  have decreasing : Antitone G := fun k l h ω hl i hi j hj =>
    hl i (hi.trans_le h) j (hj.trans_le h)
  have limit := tendsto_measure_iInter_atTop mg decreasing
    (show ∃ k, P (G k) ≠ ⊤ from ⟨0,measure_ne_top _ _⟩)
  have eq : (⋂ k, G k) = {ω | ‖A ω‖ ≤ b} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    rw [symmetric_norm_le_iff unit norming _ (symm ω) hb]
    exact ⟨fun h i j => h (max i j + 1) i (by omega) j (by omega),
      fun h _ i _ j _ => h i j⟩
  rw [←eq]
  exact ge_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp limit)
    (Eventually.of_forall finite)

/-- It suffices to bound simultaneous finite families of scalar covariance
entries, with a radius and confidence independent of the family. This applies
to the actual sample on its original probability space. -/
theorem covariance_event_of_finite_tests [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P)
    {b q : ℝ} (hb : 0 ≤ b)
    (finite : ∀ k (u : Fin k → StrongDual ℝ E), (∀ j, ‖u j‖ ≤ 1) →
      q ≤ P.real {ω | ∀ i j, |(n:ℝ)⁻¹ * ∑ s, u i (X s ω)*u j (X s ω) -
        covarianceBilinDual μ (u i) (u j)| ≤ b}) :
    q ≤ P.real {ω | ‖empirical (fun i => X i ω) - population μ‖ ≤ b} := by
  obtain ⟨f,unit,norming⟩ := exists_norming_sequence (E:=E)
  let A ω := empirical (fun i => X i ω) - population μ
  have paired (ω : Ω) (u v : StrongDual ℝ E) :
      u (A ω v) = (n:ℝ)⁻¹ * ∑ s, u (X s ω)*v (X s ω) - covarianceBilinDual μ u v := by
    simp only [A,sub_apply,map_sub,empirical_apply,map_smul,map_sum,smul_eq_mul,
      pairing_population μ mean, covarianceBilinDual_comm (μ := μ) v u]
    congr 2; apply Finset.sum_congr rfl; intro s _; ring
  apply operator_event_of_finite_tests P unit norming A _ _ hb
  · intro k
    apply (finite k (fun i => f i.val) (fun i => unit _)).trans (measureReal_mono _)
    intro ω h i hi j hj
    rw [paired]
    exact h ⟨i,hi⟩ ⟨j,hj⟩
  · intro ω u v
    rw [paired, paired, covarianceBilinDual_comm (μ := μ) u v]
    simp_rw [mul_comm (u _) (v _)]
  · intro i j
    simp_rw [paired]
    fun_prop (disch := exact (law _).aemeasurable)

end Paper.KLCovariance
