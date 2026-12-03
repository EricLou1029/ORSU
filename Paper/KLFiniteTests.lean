import Paper.KLCovariance
import Paper.KLStandardBlock
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw

/-! The simultaneous standard-Gaussian representation of finitely many dual
tests on a Banach-valued Gaussian. Width and maximum test variance are
inherited from the Banach law without a factor depending on the test count. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real Matrix Set
open scoped RealInnerProductSpace MatrixOrder
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

abbrev TestSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Read the whole list of dual evaluations simultaneously. -/
def testVector (u : Fin d → StrongDual ℝ E) : E →L[ℝ] TestSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi u)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
@[simp] theorem testVector_apply (u : Fin d → StrongDual ℝ E) (x : E) (i : Fin d) :
    testVector u x i = u i x := rfl

def testCov (μ : Measure E) (u : Fin d → StrongDual ℝ E) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => covarianceBilinDual μ (u i) (u j)

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem testCov_psd (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : Fin d → StrongDual ℝ E) : (testCov μ u).PosSemidef := by
  have matrixEq : testCov μ u = Matrix.gram ℝ (fun i => StrongDual.toLp μ 2 (u i)) := by
    ext i j
    simp only [testCov, Matrix.of_apply, Matrix.gram_apply, covarianceBilinDual,
      mean, sub_zero, Measure.map_id']
    rfl
  rw [matrixEq]
  exact Matrix.posSemidef_gram _ _

/-- The real symmetric positive square root realizes all correlations,
including when the list repeats directions or has a singular covariance. -/
def testSqrt (μ : Measure E) (u : Fin d → StrongDual ℝ E) : TestSpace d →L[ℝ] TestSpace d :=
  toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (testCov μ u))

theorem testVector_law (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : Fin d → StrongDual ℝ E) :
    μ.map (testVector u) = (stdGaussian (TestSpace d)).map (testSqrt μ u) := by
  let C := testCov μ u
  have hC : C.PosSemidef := testCov_psd μ mean u
  have eq : μ.map (testVector u) = multivariateGaussian 0 C := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map, mean, map_zero]
      exact IsGaussian.integrable_id
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (fun i j => ?_)
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have coord (i : Fin d) : (fun y : TestSpace d => ⟪(EuclideanSpace.basisFun (Fin d) ℝ).toBasis i,y⟫)
          ∘ (testVector u) = (u i) := by
        funext x
        simp [PiLp.inner_apply]
      simp_rw [coord, covarianceBilin_multivariateGaussian hC]
      simpa [C, testCov] using
        (covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id (u i) (u j)).symm
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · fun_prop
    · exact IsGaussian.memLp_two_id
  simpa [multivariateGaussian, C, testSqrt] using eq

theorem test_width_le (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : Fin d → StrongDual ℝ E) (unit : ∀ i, ‖u i‖ ≤ 1) :
    (∫ g, ‖(testSqrt μ u g).ofLp‖ ∂stdGaussian (TestSpace d)) ≤ ∫ x : E, ‖x‖ ∂μ := by
  let F := fun y : TestSpace d => ‖y.ofLp‖
  have continuousF : Continuous F := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).continuous.norm
  have integralEq := congrArg (fun m => ∫ y, F y ∂m) (testVector_law μ mean u)
  rw [integral_map (testVector u).continuous.measurable.aemeasurable continuousF.aestronglyMeasurable,
    integral_map (testSqrt μ u).continuous.measurable.aemeasurable continuousF.aestronglyMeasurable] at integralEq
  have le (x : E) : F (testVector u x) ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    exact ((u i).le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right (unit i) (norm_nonneg x))
  change (∫ g, F (testSqrt μ u g) ∂stdGaussian (TestSpace d)) ≤ _
  rw [← integralEq]
  refine integral_mono (IsGaussian.integrable_id.norm.mono'
    (continuousF.comp (testVector u).continuous).aestronglyMeasurable ?_) IsGaussian.integrable_id.norm le
  filter_upwards with x
  simpa only [F, norm_norm, id_eq] using le x

/-- Each linear row of the Gaussian representation has variance at most the
Banach covariance operator norm. -/
theorem test_row_radius (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : Fin d → StrongDual ℝ E) (i : Fin d) (unit : ‖u i‖ ≤ 1) :
    ‖(EuclideanSpace.proj i).comp (testSqrt μ u)‖ ≤ √‖population μ‖ := by
  let row := (EuclideanSpace.proj i).comp (testSqrt μ u)
  let pr := EuclideanSpace.proj (𝕜 := ℝ) i
  have hv := congrArg (fun ν => variance pr ν) (testVector_law μ mean u)
  rw [variance_map pr.continuous.aemeasurable (testVector u).continuous.aemeasurable,
      variance_map pr.continuous.aemeasurable (testSqrt μ u).continuous.aemeasurable] at hv
  change variance (u i) μ = variance row (stdGaussian (TestSpace d)) at hv
  rw [variance_dual_stdGaussian, ← covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
    ← pairing_population μ mean] at hv
  have bound := (le_abs_self (u i (population μ (u i)))).trans ((u i).le_opNorm _)
  have h₁ := mul_le_mul_of_nonneg_right unit (norm_nonneg (population μ (u i)))
  have h₂ := mul_le_mul_of_nonneg_left unit (norm_nonneg (population μ))
  have sq : ‖row‖^2 ≤ ‖population μ‖ := calc
    _ = u i (population μ (u i)) := hv.symm
    _ ≤ ‖u i‖ * ‖population μ (u i)‖ := bound
    _ ≤ ‖population μ (u i)‖ := by simpa using h₁
    _ ≤ ‖population μ‖ * ‖u i‖ := (population μ).le_opNorm _
    _ ≤ ‖population μ‖ := by simpa using h₂
  exact (Real.le_sqrt (norm_nonneg row) (population μ).opNorm_nonneg).mpr sq

/-- The joint test array of an iid Banach sample is obtained by applying the
same square root to independent standard Euclidean Gaussian rows. -/
theorem testArray_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0) {n : ℕ}
    (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P)
    (u : Fin d → StrongDual ℝ E) :
    HasLaw (fun ω i => testVector u (X i ω))
      ((Measure.pi (fun _ : Fin n => stdGaussian (TestSpace d))).map
        (fun g i => testSqrt μ u (g i))) P := by
  let ν := μ.map (testVector u)
  have obj : HasLaw (testVector u) ν μ := ⟨(testVector u).continuous.aemeasurable,rfl⟩
  have mr : MeasurePreserving (testSqrt μ u) (stdGaussian (TestSpace d)) ν :=
    ⟨(testSqrt μ u).continuous.measurable, (testVector_law μ mean u).symm⟩
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (testVector u).continuous.aemeasurable
  rw [(measurePreserving_pi (fun _ : Fin n => stdGaussian (TestSpace d)) (fun _ => ν)
    (fun _ => mr)).map_eq]
  exact (ind.comp (fun _ => testVector u) (fun _ => (testVector u).continuous.measurable)).hasLaw_pi
    (fun i => obj.comp (law i))

/-- Riesz vector for a row. Its inner product evaluates the corresponding test. -/
def testRow (μ : Measure E) (u : Fin d → StrongDual ℝ E) (i : Fin d) : TestSpace d :=
  (InnerProductSpace.toDual ℝ _).symm ((EuclideanSpace.proj i).comp (testSqrt μ u))

omit [CompleteSpace E] [SecondCountableTopology E] in
@[simp] theorem inner_testRow (μ : Measure E) (u : Fin d → StrongDual ℝ E)
    (i : Fin d) (g : TestSpace d) : ⟪testRow μ u i,g⟫ = testSqrt μ u g i :=
  InnerProductSpace.toDual_symm_apply

theorem norm_testRow_le (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : Fin d → StrongDual ℝ E) (i : Fin d) (unit : ‖u i‖ ≤ 1) :
    ‖testRow μ u i‖ ≤ √‖population μ‖ := by
  simpa [testRow] using test_row_radius μ mean u i unit

/-- The finite archive is generated from one standard Gaussian block. -/
theorem testArray_block_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0) {n : ℕ}
    (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P)
    (u : Fin d → StrongDual ℝ E) :
    HasLaw (fun ω i => testVector u (X i ω))
      ((stdGaussian (GaussianBlock n d)).map
        (fun g i => testSqrt μ u (blockRows g i))) P := by
  have h := testArray_law P μ mean X law ind u
  rw [← (blockRows_measurePreserving n d).map_eq, Measure.map_map (by fun_prop)
    (continuous_blockRows n d).measurable] at h
  exact h

/-- Finite matrix of errors tested against all pairs, with the manuscript's
normalization and population covariance. -/
def testErrors {n : ℕ} (μ : Measure E) (u : Fin d → StrongDual ℝ E)
    (y : Fin n → TestSpace d) (i j : Fin d) :=
  (n : ℝ)⁻¹ * ∑ k, y k i * y k j - testCov μ u i j

theorem testErrors_eval {n : ℕ} (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (u : Fin d → StrongDual ℝ E) (x : Fin n → E) (i j : Fin d) :
    testErrors μ u (fun k => testVector u (x k)) i j =
      u j ((empirical x - population μ) (u i)) := by
  simp [testErrors, testCov, empirical_apply, pairing_population μ mean]

theorem bilinearErrors_block_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    {n : ℕ} (X : Fin n → Ω → E) (law : ∀ i, HasLaw (X i) μ P) (ind : iIndepFun X P)
    (u : Fin d → StrongDual ℝ E) :
    HasLaw (fun ω i j => u j ((empirical (fun k => X k ω) - population μ) (u i)))
      ((stdGaussian (GaussianBlock n d)).map
        (fun g => testErrors μ u (fun i => testSqrt μ u (blockRows g i)))) P := by
  let F := fun (y : Fin n → TestSpace d) => testErrors μ u y
  let G := fun (g : GaussianBlock n d) i => testSqrt μ u (blockRows g i)
  have mf : Measurable F := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    change Measurable (fun y : Fin n → TestSpace d => (n : ℝ)⁻¹ * ∑ k, y k i * y k j - testCov μ u i j)
    fun_prop
  have mg : Measurable G := by dsimp [G]; fun_prop
  have app : HasLaw F (((stdGaussian (GaussianBlock n d)).map G).map F)
      ((stdGaussian (GaussianBlock n d)).map G) := ⟨mf.aemeasurable,rfl⟩
  have h := app.fun_comp (testArray_block_law P μ mean X law ind u)
  rw [Measure.map_map mf mg] at h
  convert h using 1 <;> try rfl
  funext ω i j
  exact (testErrors_eval μ mean u (fun k => X k ω) i j).symm

end Paper.KLCovariance
