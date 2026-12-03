import Paper.KLCorollaryTwo
import Paper.KLArchiveCoverage

/-! Application of the proved covariance concentration theorem to §13 and Appendix I. -/
noncomputable section
namespace Paper.GaussianArchive
open MeasureTheory ProbabilityTheory Real Set Paper.KLCovariance ScalarPrice
open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Independent centered Gaussian samples with a common covariance produce the archive event,
which gives simultaneous coverage after intersecting the physical event. -/
theorem gaussian_sample_simultaneous_coverage (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → Space d) (hn : 0 < n) (meas : ∀ i, Measurable (X i))
    (g : ∀ i, HasGaussianLaw (X i) P) (center : ∀ i, ∫ ω, X i ω ∂P = 0)
    (ind : iIndepFun X P) (C : Endom d)
    (cov : ∀ i (u v : Space d), ⟪v,C u⟫ =
      covariance (fun ω => ⟪u,X i ω⟫) (fun ω => ⟪v,X i ω⟫) P)
    {S R α β ξ : ℝ}
    (scale : ‖C‖ ≤ S)
    (rank : (∫ ω, ‖X ⟨0,hn⟩ ω‖ ∂P)^2/‖C‖ ≤ R)
    (hα : α ∈ Ioo 0 1) (hξ : 0 < ξ)
    (radius : tailConstant*S*fourTerms n R (max 1 (-log α)) ≤ ξ)
    {B : Set Ω} (hm : MeasurableSet B) (phys : 1-β ≤ P.real B) :
    let A := {ω | ‖sampleCovariance X ω-C‖ ≤ ξ}
    let G := A ∩ B
    MeasurableSet A ∧ 1-α ≤ P.real A ∧
      (∀ ω ∈ A, ∀ v a, OrderedFrame C v a → ∀ (k : Fin d) (M : ℝ) (x : Space d),
        x ∈ leadingSpan v k → ‖x‖ ≤ M → x ∈ covarianceClass (sampleCovariance X ω) k ξ M) ∧
      MeasurableSet G ∧ max 0 (1-α-β) ≤ P.real G ∧
        ∀ ω ∈ G, Reporting.allRecoveryBounds C (sampleCovariance X ω) ξ := by
  apply archive_coverage_of_gaussian_tail P X hn meas g center ind C cov
    (by norm_num [tailConstant] : 0 ≤ tailConstant) _ scale rank hα hξ radius hm phys
  intro μ _ cent _ hN law independent
  exact (corollary_two P μ cent hN X law independent).1

end Paper.GaussianArchive
