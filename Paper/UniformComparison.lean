import Paper.EllipsoidOuter
import Paper.Ellipsoid

/-! The complete uniform recovery comparison (Theorem 3.1). -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]

/-- The three inclusions and risk comparison with the exact constants
B_* and C_ell. Every minimax rule on the comparison ellipsoid obeys the
stated guarantee on K, in particular every minimax linear rule. -/
theorem uniform_recovery_comparison (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M ε : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hε : 0 ≤ ε)
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) :
    let B := ellipsoidBeta a k δ
    let c := 2+2*B/Real.sqrt 3
    let S := recoveryEllipsoid (spectralDeficit v a k) B δ M
    let K := covarianceClass A k δ M
    (∀ x ∈ S, c⁻¹ • x ∈ halfDiff K) ∧ halfDiff K ⊆ S ∧ K ⊆ S ∧
      c⁻¹ * VectorRisk.risk S O T (c*ε) ≤ VectorRisk.risk K O T ε ∧
      VectorRisk.risk K O T ε ≤ VectorRisk.risk S O T ε ∧
      (∀ L : F → G, VectorRisk.bounds S O T ε L (VectorRisk.risk S O T ε) →
        VectorRisk.bounds K O T ε L (c*VectorRisk.risk K O T ε)) ∧
      ∃ L : F →L[ℝ] G, VectorRisk.bounds S O T ε L (VectorRisk.risk S O T ε) ∧
        VectorRisk.bounds K O T ε L (c*VectorRisk.risk K O T ε) := by
  intro B c S K
  have hB : 0 < B := ellipsoidBeta_pos _ _ _
  let D := spectralDeficit v a k
  let W := recoveryWeight D B δ
  let R := recoveryRadius B M
  have eq : S = {x | ⟪x,W x⟫ ≤ R^2} := recoveryEllipsoid_eq_sublevel _ hB.le
  have hR : 0 < R := mul_pos hM (Real.sqrt_pos.mpr (by positivity))
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨x,hx,ho,hr⟩ := Ellipsoid.risk_eq_max W O T (recoveryWeight_positive _ hB.le)
    (fun _ hx => recoveryWeight_definite _ hB.le hx) hR (mul_nonneg hc.le hε)
  have sharp : ∃ x ∈ S, ‖O x‖ ≤ c*ε ∧ VectorRisk.risk S O T (c*ε) = ‖T x‖ := by
    rw [eq]
    exact ⟨x,hx,ho,hr⟩
  obtain ⟨low,high,all⟩ := covariance_recovery_transfer hA hf k hδ hM.le hε O T sharp
  obtain ⟨L,hl⟩ := Ellipsoid.linear_optimal W O T (recoveryWeight_positive _ hB.le)
    (fun _ hx => recoveryWeight_definite _ hB.le hx) hR hε
  have opt : VectorRisk.bounds S O T ε L (VectorRisk.risk S O T ε) := eq ▸ hl
  exact ⟨fun _ hx => recoveryEllipsoid_inner hA hf k hδ hM.le hB hx,
    recoveryEllipsoid_halfDiff_outer hA hf k hδ hM.le,
    recoveryEllipsoid_outer hA hf k hδ hM.le,
    low,high,all,L,opt,all L opt⟩

end Paper

