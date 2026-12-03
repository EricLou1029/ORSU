import Paper.GaussianRecovery
import Paper.MomentReduction

/-! Theorem 10.1, including both noise regimes, all optimal dual
decoders, and the Gaussian comparison against the unrestricted minimax risk. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target
open scoped Pointwise
variable {n s : ℕ} {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace F] [MeasurableSpace G]

/-- The exact primal moment value, dual optimizers and deterministic error certificate
of Theorem 10.1. The two Gaussian constants are stated under the manuscript's gauge assumption. -/
theorem theorem_10_1 (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) :
    let B := coordinateSquares S
    let K₀ : Set (Space n) := {x | ‖x‖ ≤ M ∧ J x ∈ S}
    let opt := primalOpt J O T B M ε
    let N := kernelCoordinates O
    IsGreatest (gramTrace T '' primalSet J O B M ε) opt ∧
    (0 < ε → IsLeast (dualValue B M ε '' {p | dualFeasible J O T p}) opt ∧
      ∀ p, dualFeasible J O T p → dualValue B M ε p = opt →
        VectorRisk.bounds K₀ O T ε (Ellipsoid.quadraticDecoder (priorOperator J p) O T p.2.1) (Real.sqrt opt)) ∧
    (ε = 0 → IsGreatest (gramTrace (T.comp N.toContinuousLinearMap) '' reducedSet N J B M) opt ∧
      IsLeast (reducedCost B M '' {p | reducedFeasible N J T p}) opt ∧
      ∀ p, reducedFeasible N J T p → reducedCost B M p = opt →
        VectorRisk.bounds K₀ O T ε (compressedDecoder N.toContinuousLinearMap (priorOperator J (noNoise p)) O T)
          (Real.sqrt opt)) ∧
    (∀ (K : Set (Space n)) (κ C : ℝ), IsCompact K → K.Nonempty → 1 ≤ κ →
      gaussianGaugeBound S C → convexHull ℝ K ⊆ K₀ → K₀ ⊆ κ • halfDiff K →
      Real.sqrt opt ≤ κ * Real.sqrt ((if ε=0 then 1 else 2)+C^2) * VectorRisk.risk K O T (ε/κ)) := by
  intro B K₀ opt N
  have hr := kernelCoordinates_range O
  have zscores := zero_scores_eq N J O T hr B M
  have zeq : primalOpt J O T B M 0 =
      sSup (gramTrace (T.comp N.toContinuousLinearMap) '' reducedSet N J B M) :=
    congrArg sSup zscores
  have z := reduced_duality N J T hS hc hsym hne solid hv hM
  constructor
  · rcases hε.eq_or_lt with h|hp
    · change IsGreatest (gramTrace T '' primalSet J O B M ε) (primalOpt J O T B M ε)
      rw [←h,zeq,zscores]
      exact z.1
    · exact (square_moment_recovery J O T hS hc hsym hne solid hv hM hp).1
  refine ⟨fun hp => (square_moment_recovery J O T hS hc hsym hne solid hv hM hp).2,?_,?_⟩
  · rintro rfl
    have e : opt=_ := zeq
    refine ⟨e ▸ z.1,e ▸ z.2,?_⟩
    intro p hd eq
    rw [←eq]
    exact reduced_decoder_certificate N J O T hr hS hM.le hd
  · intro K κ C hK hn hκ hg _hsand henv
    rcases hε.eq_or_lt with h|hp
    · change Real.sqrt (primalOpt J O T B M ε) ≤ _
      rw [←h,if_pos rfl,zero_div,zeq]
      exact gaussian_risk_zero N J O T hr hS hc hsym hne solid hv hK hn hM hκ hg henv
    · rw [if_neg hp.ne']
      exact gaussian_risk_positive J O T hS hc hsym hne solid hv hK hn hM hp hκ hg henv

end Paper.Moment
