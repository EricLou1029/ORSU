import Paper.CoupledDiscrepancy

/-! The Euclidean joint-disturbance specialization of §13. -/
noncomputable section
namespace Paper
open Set ScalarPrice VectorRisk PaperGeometry
open scoped RealInnerProductSpace
variable {E D F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem support_closedBall_zero (u : D) {ρ : ℝ} (hp : 0≤ρ) : support (Metric.closedBall 0 ρ) u=ρ*‖u‖ := by
  obtain ⟨x,hx,he,hi⟩ := support_hull_max (isCompact_closedBall (0:D) ρ) ⟨0,by simpa⟩ u
  rw [(convex_closedBall (0:D) ρ).convexHull_eq] at he
  have hnorm : ‖x‖≤ρ := by simpa using hx
  rw [he]
  apply le_antisymm ((real_inner_le_norm u x).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hnorm (norm_nonneg u)))
  by_cases z : u=0
  · simp [z]
  let y := (ρ/‖u‖) • u
  have yp : ‖y‖=ρ := by simp [y,norm_smul,Real.norm_eq_abs,z,hp]
  have yval := hi y (by simp [yp] : y∈Metric.closedBall 0 ρ)
  change ⟪u,(ρ/‖u‖) • u⟫ ≤ _ at yval
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at yval
  have eq : ρ/‖u‖*‖u‖^2=ρ*‖u‖ := by field_simp
  rwa [eq] at yval

theorem coupled_ball_price [MeasurableSpace F] [BorelSpace F]
    {K : Set E} (hk : IsCompact K) (nk : K.Nonempty) (sk : ∀ x∈K, -x∈K)
    (dk : halfDiff K=convexHull ℝ K) (O : E →L[ℝ] F) (U : D →L[ℝ] F)
    (l : E) (b : D) {ε ρ : ℝ} (he : 0≤ε) (hp : 0≤ρ) :
    let P := coupledClass K (Metric.closedBall 0 ρ)
    let A := coupledObservation O U
    let t := WithLp.toLp 2 (l,b)
    let cost := fun z : F => support (convexHull ℝ K) (l-O.adjoint z)+ρ*‖b-U.adjoint z‖+ε*‖z‖
    IsLeast (range cost) (ScalarPrice.risk P A (innerSL ℝ t) ε) ∧
      ∀ z : F, cost z=ScalarPrice.risk P A (innerSL ℝ t) ε →
        Bounds P A (innerSL ℝ t) ε (innerSL ℝ z) (cost z) := by
  simpa only [support_closedBall_zero _ hp] using coupled_discrepancy_price hk nk sk dk
    (isCompact_closedBall (0:D) ρ) ⟨0,by simpa⟩ (convex_closedBall _ _)
    (fun x hx => by simpa using hx) O U l b he
end Paper
