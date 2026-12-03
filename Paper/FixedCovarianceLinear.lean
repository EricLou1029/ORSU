import Paper.FixedCovariance
import Paper.FixedLinear

/-! The linear limit of Theorem 11.5 with the original spectral state class and noise. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Filter ScalarPrice VectorRisk
open scoped Topology
variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
  {N G : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

theorem covariance_linear_limit (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k j : Fin n) (idx : ι ⊕ κ ≃ Fin n)
    (hi : ∀ i,idx (.inl i) ≤ k) (hj : ∀ i,j ≤ idx (.inr i)) (hkj : k<j)
    {M ν : ℝ} (hM : 0<M) (hg : a j<a k) (hν : 0≤ν)
    (O : Space n →L[ℝ] N) (T : Space n →L[ℝ] G) :
    let c := covarianceGeometry hA hf k j idx hi hj hkj hM hg
    let e := frameSplit hf.1 idx
    let O' := O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let T' := T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (headMap O').toLinearMap.ker ≤ (headMap T').toLinearMap.ker →
    Tendsto (fun δ => VectorRisk.linearRisk (covarianceClass A k δ M) O T (ν*δ)/δ)
      (𝓝[>] 0) (𝓝 (linearCoefficient c O' T' ν)) := by
  dsimp only
  intro hdet
  have h := linear_limit (covarianceGeometry hA hf k j idx hi hj hkj hM hg) _ _ hdet hν
  simpa only [covarianceGeometry,linearRisk_image] using h

end Paper.FixedExperiment
