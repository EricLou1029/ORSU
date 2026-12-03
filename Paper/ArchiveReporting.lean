import Paper.Reporting
import Paper.EllipsoidOuter
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! Simultaneous recovery on the sample covariance event of §13. -/
noncomputable section
namespace Paper.Reporting
open MeasureTheory ScalarPrice Set

/-- On one realization of the archive, the Appendix I bound holds for every
candidate experiment satisfying the physical state and noise bounds. Both
frames may vary, including within repeated eigenspaces. -/
def allRecoveryBounds {d : ℕ} (C A : Endom d) (ξ : ℝ) : Prop :=
  ∀ (v w : Fin d → Space d) (a b : Fin d → ℝ),
    OrderedFrame C v a → OrderedFrame A w b → ∀ (k : Fin d)
    (x : Space d) (M κ ε : ℝ), ‖x‖ ≤ M →
    ‖x - (leadingSpan v k).starProjection x‖ ≤ κ →
    ∀ {m p : ℕ} (O : Space d →L[ℝ] Space m) (T : Space d →L[ℝ] Space p)
      (e : Space m), ‖e‖ ≤ ε →
      let E := recoveryEllipsoid (spectralDeficit w b k) (ellipsoidBeta b k ξ) ξ M
      let ν := ε + ‖O‖ * κ
      ∀ D : Space m → Space p, VectorRisk.bounds E O T ν D (VectorRisk.risk E O T ν) →
        ‖D (O x + e) - T x‖ ≤ VectorRisk.risk E O T ν + ‖T‖ * κ

theorem allRecoveryBounds_of_mem {d : ℕ} {C A : Endom d} {ξ : ℝ}
    (hc : C.IsPositive) (ha : A.IsPositive) (hξ : 0 < ξ) (near : ‖A-C‖ ≤ ξ) :
    allRecoveryBounds C A ξ := by
  intro v w a b pop emp k x M κ ε amp discrepancy m p O T e noise E ν D opt
  have projected := population_projection hc pop k near amp
  have member := recoveryEllipsoid_outer ha emp k hξ ((norm_nonneg x).trans amp) projected
  exact target_bound O T opt member discrepancy noise

/-- Convert a measurable archive radius into the common event on which
all physically admissible experiments are covered. The physical event may
depend on the archive and the observations. -/
theorem archive_simultaneous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (C : Endom d) (A : Ω → Endom d)
    (hc : C.IsPositive) (ha : ∀ ω, (A ω).IsPositive) (meas : Measurable A)
    {ξ α β : ℝ} (hξ : 0 < ξ) {P : Set Ω} (hp : MeasurableSet P)
    (physical : 1-β ≤ μ.real P) (archive : 1-α ≤ μ.real {ω | ‖A ω-C‖ ≤ ξ}) :
    let G := {ω | ‖A ω-C‖ ≤ ξ} ∩ P
    MeasurableSet G ∧ max 0 (1-α-β) ≤ μ.real G ∧
      ∀ ω ∈ G, allRecoveryBounds C (A ω) ξ := by
  intro G
  have hm : MeasurableSet {ω | ‖A ω-C‖ ≤ ξ} :=
    measurableSet_le (Continuous.measurable (f := fun B : Endom d => ‖B-C‖)
      (by fun_prop) |>.comp meas) measurable_const
  obtain ⟨prob, valid⟩ := simultaneous μ hm hp archive physical
    (fun ω (_ : Unit) => allRecoveryBounds C (A ω) ξ)
    (fun ω h _ _ => allRecoveryBounds_of_mem hc (ha ω) hξ h) (fun _ => ())
  exact ⟨hm.inter hp, prob, valid⟩

end Paper.Reporting
