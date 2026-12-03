import Paper.KLChevetFinite
import Paper.KLFiniteTests
import Paper.KLStandardBlock

/-! Conditional Chevet comparison on the original product probability space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Matrix FoML.ToMathlib
open scoped BigOperators MatrixOrder

namespace Paper.KLCovariance
open Paper.KLChevet
variable {m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem toLp_std (m : ℕ) : MeasurePreserving (@WithLp.toLp 2 (Fin m → ℝ))
    (stdGaussianPi m) (stdGaussian (TestSpace m)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩

private theorem array_std (n m : ℕ) :
    MeasurePreserving (fun (g : Fin (n * m) → ℝ) (i : Fin n) =>
      WithLp.toLp 2 (fun k : Fin m => g (finProdFinEquiv (i,k)))) (stdGaussianPi (n*m))
      (Measure.pi fun _ : Fin n => stdGaussian (TestSpace m)) := by
  have reindex := (measurePreserving_piCongrLeft (fun _ : Fin (n*m) => gaussianReal 0 1)
    (@finProdFinEquiv n m)).symm _
  have lp : MeasurePreserving (@WithLp.toLp 2 (Fin n × Fin m → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (stdGaussian (GaussianBlock n m)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact ((blockRows_measurePreserving n m).comp lp).comp reindex

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem testSqrt_eval (μ : Measure E) (u : Fin m → StrongDual ℝ E)
    (g : Fin m → ℝ) (j : Fin m) :
    testSqrt μ u (WithLp.toLp 2 g) j = ((CFC.sqrt (testCov μ u)).mulVec g) j := rfl

private theorem test_matrix_radius (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : Fin m → StrongDual ℝ E) (unit : ∀ i, ‖u i‖ ≤ 1) (j : Fin m) :
    ∑ k, (CFC.sqrt (testCov μ u) j k)^2 ≤ (Real.sqrt ‖population μ‖)^2 := by
  let row := (EuclideanSpace.proj j).comp (testSqrt μ u)
  have v := variance_map (μ := stdGaussianPi m) (X := row) row.continuous.aemeasurable
    (toLp_std m).measurable.aemeasurable
  rw [(toLp_std m).map_eq, variance_dual_stdGaussian] at v
  have rid : (row ∘ WithLp.toLp 2) = (fun g : Fin m → ℝ => ∑ k, CFC.sqrt (testCov μ u) j k * g k) := by
    funext g
    exact testSqrt_eval μ u g j
  rw [rid] at v
  rw [variance_linear_stdGaussianPi] at v
  rw [←v]
  exact pow_le_pow_left₀ (norm_nonneg row) (test_row_radius μ mean u j (unit j)) 2

private theorem test_matrix_width [Nonempty (Fin m)] (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) (u : Fin m → StrongDual ℝ E) (unit : ∀ i, ‖u i‖ ≤ 1) :
    width (CFC.sqrt (testCov μ u)) ≤ ∫ x, ‖x‖ ∂μ := by
  let A := CFC.sqrt (testCov μ u)
  let F := fun g : TestSpace m => ‖(testSqrt μ u g).ofLp‖
  have hF : Continuous F := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).continuous.norm.comp
    (testSqrt μ u).continuous
  have hFi : Integrable F (stdGaussian (TestSpace m)) := by
    let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toContinuousLinearMap.comp
      (testSqrt μ u)
    exact (T.integrable_comp IsGaussian.integrable_id).norm
  refine le_trans ?_ (test_width_le μ mean u unit)
  change width A ≤ ∫ g, F g ∂stdGaussian (TestSpace m)
  rw [←(toLp_std m).hasLaw.integral_comp hF.aestronglyMeasurable]
  apply integral_mono (integrable_iSup_mulVec A) ((toLp_std m).integrable_comp_of_integrable hFi)
  intro g
  apply ciSup_le
  intro j
  exact (le_abs_self _).trans (norm_le_pi_norm (A.mulVec g) j)

/-- Apply the finite Gaussian comparison conditionally on an arbitrary deterministic
coefficient matrix. The tested variables are sampled from the given Banach law. -/
theorem conditional_chevet [Nonempty (Fin m)] (μ : Measure E) [IsGaussian μ]
    (mean : ∫ x, x ∂μ = 0) (u : Fin m → StrongDual ℝ E) (unit : ∀ j, ‖u j‖ ≤ 1)
    (B : Matrix (Fin m) (Fin n) ℝ) {S : ℝ} (hS : 0 ≤ S) (rad : ∀ j, ∑ k, B j k ^ 2 ≤ S ^ 2) :
    (∫ x : Fin n → E, ⨆ j, ∑ i, B j i * u j (x i) ∂(Measure.pi fun _ => μ)) ≤
       2 * Real.sqrt ‖population μ‖ * width B + 2 * S * ∫ x, ‖x‖ ∂μ := by
  let A := CFC.sqrt (testCov μ u)
  let F := fun (z : Fin n → TestSpace m) => ⨆ j, ∑ i, B j i * z i j
  have hF : Measurable F := by dsimp [F]; apply Measurable.iSup; intro j; fun_prop
  have law : MeasurePreserving (testVector u) μ (μ.map (testVector u)) :=
    ⟨(testVector u).continuous.measurable, rfl⟩
  have glaw : MeasurePreserving (testSqrt μ u) (stdGaussian (TestSpace m)) (μ.map (testVector u)) :=
    ⟨(testSqrt μ u).continuous.measurable, (testVector_law μ mean u).symm⟩
  have push := measurePreserving_pi (fun _ : Fin n => μ) _ (fun _ => law)
  have pushG := (measurePreserving_pi (fun _ : Fin n => stdGaussian (TestSpace m)) _
    (fun _ => glaw)).comp (array_std n m)
  change (∫ x : Fin n → E, (F ∘ (fun y i => testVector u (y i))) x ∂(Measure.pi fun _ => μ)) ≤ _
  rw [push.hasLaw.integral_comp hF.aestronglyMeasurable, ←pushG.hasLaw.integral_comp hF.aestronglyMeasurable]
  calc
    _ = width (tensorRows B A) := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (⨆ j, ∑ i, B j i * testSqrt μ u (WithLp.toLp 2
        (fun k : Fin m => g (finProdFinEquiv (i,k)))) j) = ⨆ j, ((tensorRows B A).mulVec g) j
      apply congrArg iSup
      funext j
      change (∑ i, B j i * ((A.mulVec (fun k => g (finProdFinEquiv (i,k)))) j)) =
        (tensorRows B A).mulVec g j
      rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp]
      simp only [tensorRows, Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type,
        Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    _ ≤ _ := (width_tensorRows_le B A hS (Real.sqrt_nonneg _) rad
      (test_matrix_radius μ mean u unit)).trans <| add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (test_matrix_width μ mean u unit) (show 0 ≤ 2*S by positivity))

end Paper.KLCovariance
