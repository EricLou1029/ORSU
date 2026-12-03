import Paper.KLCovariance
import Paper.KLGaussianMoment
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! The dimension-independent lower bound on the effective rank of a
nonzero centered Gaussian covariance operator on a real Banach space. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem effectiveRank_lower (μ : Measure E) [IsGaussian μ] (mean : ∫ x, x ∂μ = 0)
    (nonzero : population μ ≠ 0) : 2 / π ≤ effectiveRank μ := by
  let c := 2 / √(2*π)
  let m := ∫ x : E, ‖x‖ ∂μ
  let L := StrongDual.toLp (𝕜:=ℝ) μ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have pair (u v : StrongDual ℝ E) : covarianceBilinDual μ u v = ⟪L u, L v⟫ := by
    simp only [covarianceBilinDual, mean, sub_zero, Measure.map_id']
    rfl
  have bound (u : StrongDual ℝ E) : c * ‖L u‖ ≤ ‖u‖ * m := by
    have var : variance u μ = ‖L u‖^2 := by
      rw [← covarianceBilinDual_self_eq_variance (IsGaussian.memLp_two_id (μ:=μ)),
        pair, real_inner_self_eq_norm_sq]
    rw [← integral_const_mul]
    have mom := centered_abs_projection μ mean u
    rw [var, Real.sqrt_sq (norm_nonneg _)] at mom
    rw [mul_comm, ← mom]
    exact integral_mono (IsGaussian.integrable_dual μ u).abs
      (IsGaussian.integrable_id.norm.const_mul _) (fun x => u.le_opNorm x)
  have op : ‖population μ‖ ≤ m^2 / c^2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    obtain ⟨v, hv, eq⟩ := exists_dual_vector'' ℝ (population μ u)
    have pcs : ‖population μ u‖ ≤ ‖L u‖ * ‖L v‖ :=
      calc _ = v (population μ u) := eq.symm
           _ = ⟪L u, L v⟫ := (pairing_population μ mean u v).trans (pair u v)
           _ ≤ _ := real_inner_le_norm _ _
    have vv : c*‖L v‖ ≤ m := (bound v).trans (by simpa using mul_le_mul_of_nonneg_right hv hm)
    have prod := mul_le_mul (bound u) vv (by positivity) (by positivity)
    have aux := mul_le_mul_of_nonneg_left pcs (sq_nonneg c)
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
      (show ‖population μ u‖*c^2 ≤ m^2*‖u‖ by nlinarith only [aux, prod]) |>.trans_eq
    ring
  have ceq : c^2 = 2 / π := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  change 2 / π ≤ m^2 / ‖population μ‖
  have hpop : 0 < ‖population μ‖ := by
    by_contra! h
    apply nonzero
    ext u
    exact norm_le_zero_iff.mp (((population μ).le_opNorm u).trans
      (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)))
  rw [← ceq, le_div_iff₀ hpop, mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos hc)).mp op

end Paper.KLCovariance
