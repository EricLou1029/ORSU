import Paper.MomentTrace
import Paper.CompressedDecoder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Centered Gaussian realization of every feasible moment matrix, singular cases included. -/
noncomputable section
namespace Paper.Moment
open MeasureTheory ProbabilityTheory Set ScalarPrice Target
open scoped RealInnerProductSpace
variable {n s : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def momentGaussian (V : Endom n) (hp : V.IsPositive) : Measure (Space n) :=
  (stdGaussian (Space n)).map (psd_root V hp).choose.adjoint

instance momentGaussian_isGaussian (V : Endom n) (hp : V.IsPositive) : IsGaussian (momentGaussian V hp) := by
  unfold momentGaussian
  infer_instance

theorem momentGaussian_mean (V : Endom n) (hp : V.IsPositive) : ∫ x, x ∂(momentGaussian V hp) = 0 := by
  rw [momentGaussian,ContinuousLinearMap.integral_id_map IsGaussian.integrable_id _,integral_id_stdGaussian,map_zero]

theorem momentGaussian_covariance (V : Endom n) (hp : V.IsPositive) (u v : Space n) :
    covarianceBilin (momentGaussian V hp) u v = ⟪u,V v⟫ := by
  let P := (psd_root V hp).choose
  have eq : P.adjoint.comp P = V := (psd_root V hp).choose_spec
  rw [momentGaussian,covarianceBilin_map IsGaussian.memLp_two_id,covarianceBilin_stdGaussian]
  simp only [ContinuousLinearMap.adjoint_adjoint]
  change ⟪P u,P v⟫ = _
  rw [←P.adjoint_inner_right,←eq]
  rfl

theorem momentGaussian_inner (V : Endom n) (hp : V.IsPositive) (u : Space n) :
    ∫ x, ⟪u,x⟫^2 ∂(momentGaussian V hp) = ⟪u,V u⟫ := by
  have eq := momentGaussian_covariance V hp u u
  rw [covarianceBilin_apply IsGaussian.memLp_two_id] at eq
  simpa [id_def,momentGaussian_mean,pow_two] using eq

theorem gaussian_sq_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ]
    (A : E →L[ℝ] G) : Integrable (fun x => ‖A x‖^2) μ := by
  exact ((A.comp_memLp' (IsGaussian.memLp_two_id (μ := μ))).norm.integrable_sq)

theorem momentGaussian_energy (V : Endom n) (hp : V.IsPositive) (T : Space n →L[ℝ] G) :
    ∫ x, ‖T x‖^2 ∂(momentGaussian V hp) = gramTrace T V := by
  let b := stdOrthonormalBasis ℝ G
  let μ := momentGaussian V hp
  have integ (i) : Integrable (fun x => ⟪b i,T x⟫^2) μ :=
    (((innerSL ℝ (b i)).comp T).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))).integrable_sq
  rw [show (fun x : Space n => ‖T x‖^2) = (fun x => ∑ i, ⟪b i,T x⟫^2) by
    funext x; exact (b.sum_sq_inner_right _).symm, integral_finsetSum _ (fun i _ => integ i)]
  change _ = LinearMap.trace ℝ (Space n) (T.adjoint.toLinearMap.comp (T.toLinearMap.comp V.toLinearMap))
  rw [LinearMap.trace_comp_comm',LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x, ⟪b i,T x⟫^2 ∂μ) = ⟪b i, T (V (T.adjoint (b i)))⟫
  simp_rw [←T.adjoint_inner_left]
  exact momentGaussian_inner V hp _

theorem momentGaussian_trace (V : Endom n) (hp : V.IsPositive) :
    ∫ x, ‖x‖^2 ∂(momentGaussian V hp) = traceVal V := by
  simpa [gramTrace,traceVal,ContinuousLinearMap.adjoint_id] using momentGaussian_energy V hp (ContinuousLinearMap.id ℝ _)

theorem momentGaussian_coordinate (V : Endom n) (hp : V.IsPositive) (J : Space n →L[ℝ] Space s) (i : Fin s) :
    ∫ x, ((J x) i)^2 ∂(momentGaussian V hp) = squareMoment J V i := by
  let b := EuclideanSpace.basisFun (Fin s) ℝ i
  have coord (x : Space n) : (J x) i=⟪J.adjoint b,x⟫ := by
    rw [J.adjoint_inner_left]
    simp [b,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  simp_rw [coord]
  rw [momentGaussian_inner,squareMoment_diagonal]
  exact J.adjoint_inner_left _ _
end Paper.Moment
