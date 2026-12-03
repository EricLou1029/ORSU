import Paper.KLWeightedGaussian
import Paper.KLChevetFinite
import Paper.KLChevetRadius
import Paper.GaussianClip

/-! The integrated Gaussian width of the random coefficient matrix in Chevet's inequality. -/

noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory FoML.ToMathlib
open scoped BigOperators

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]

/-- The expected Euclidean norm of `n` independent standard normal coordinates is at most `√n`. -/
theorem gaussianPi_integral_sqrt_sum_sq_le (n : ℕ) :
    (∫ g, Real.sqrt (∑ i, (g i)^2) ∂stdGaussianPi n) ≤ Real.sqrt (n : ℝ) := by
  have hi : Integrable (fun g : Fin n → ℝ => ∑ i, (g i)^2) (stdGaussianPi n) :=
    integrable_finsetSum _ fun i _ => (integrable_eval_and_sq_stdGaussianPi i).2
  have hx := (sqrt_expectation hi (fun g => Finset.sum_nonneg fun i _ => sq_nonneg (g i))).2
  have coord (i : Fin n) : (∫ g, (g i)^2 ∂stdGaussianPi n) = 1 :=
    ((hasLaw_eval_stdGaussianPi i).integral_comp (f := fun x : ℝ => x^2)
      (by fun_prop)).trans GaussianClip.standard_second
  simpa [integral_finsetSum _ (fun i _ => (integrable_eval_and_sq_stdGaussianPi i).2), coord] using hx

/-- Joint integrability and the dimension-free width estimate for an arbitrary
nonempty finite family in the dual unit ball. -/
theorem sample_width_integrable_le {n m : ℕ} [Nonempty (Fin m)] (μ : Measure E) [IsGaussian μ]
    (center : ∫ x, x ∂μ = 0) {P : Measure Ω} [IsProbabilityMeasure P] (Y : Fin n → Ω → E)
    (law : ∀ i, HasLaw (Y i) μ P) (indep : iIndepFun Y P)
    (v : Fin m → StrongDual ℝ E) (unit : ∀ j, ‖v j‖ ≤ 1) :
    let B := fun ω => Matrix.of (fun (j : Fin m) (i : Fin n) => v j (Y i ω))
    Integrable (fun ω => KLChevet.width (B ω)) P ∧
      (∫ ω, KLChevet.width (B ω) ∂P) ≤ Real.sqrt (n : ℝ) * ∫ x, ‖x‖ ∂μ := by
  intro B
  let σ := stdGaussianPi n
  let Z (p : (Fin n → ℝ) × Ω) : E := ∑ i, p.1 i • Y i p.2
  let H (x : E) : ℝ := ⨆ j, v j x
  have zi : Integrable Z (σ.prod P) := integrable_finsetSum _ fun i _ =>
    (integrable_eval_stdGaussianPi i).smul_prod (law i).hasGaussianLaw.integrable
  have hm : Measurable H := Measurable.iSup fun j => (v j).continuous.measurable
  have hb (x : E) : |H x| ≤ ‖x‖ := by
    have each (j) : |v j x| ≤ ‖x‖ := ((v j).le_opNorm x).trans
      (by simpa using mul_le_mul_of_nonneg_right (unit j) (norm_nonneg x))
    apply abs_le.mpr
    constructor
    · let j := Classical.arbitrary (Fin m)
      exact (abs_le.mp (each j)).1.trans (le_ciSup (Set.finite_range (fun l => v l x)).bddAbove j)
    · exact ciSup_le fun j => (abs_le.mp (each j)).2
  have hi : Integrable (fun p => H (Z p)) (σ.prod P) := zi.norm.mono'
    (hm.comp_aemeasurable zi.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun p => hb (Z p))
  have hf (ω : Ω) : KLChevet.width (B ω) = ∫ g, H (Z (g,ω)) ∂σ := by
    unfold KLChevet.width
    apply integral_congr_ae
    filter_upwards with g
    congr 1
    funext j
    simp [Z,B,Matrix.mulVec,dotProduct,mul_comm]
  simp_rw [hf]
  refine ⟨hi.integral_prod_right, ?_⟩
  calc
    _ = ∫ p, H (Z p) ∂σ.prod P := (integral_prod_symm _ hi).symm
    _ ≤ ∫ p, ‖Z p‖ ∂σ.prod P := integral_mono hi zi.norm
      (fun p => (le_abs_self _).trans (hb (Z p)))
    _ = ∫ g, Real.sqrt (∑ i, (g i)^2) * ∫ x, ‖x‖ ∂μ ∂σ := by
      rw [integral_prod _ zi.norm]
      apply integral_congr_ae
      exact ae_of_all _ fun g => weighted_sum_norm_integral μ center Y law indep g
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (gaussianPi_integral_sqrt_sum_sq_le n)
        (integral_nonneg fun _ => norm_nonneg _)

end Paper.KLCovariance
