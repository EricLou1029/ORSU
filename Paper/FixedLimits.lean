import Paper.FixedUpper
import Paper.FixedLower
import Paper.FixedCoefficients
import Paper.FixedCovarianceLinear

/-! Fixed-experiment limits in Theorem 11.5, in the original covariance model. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Filter ScalarPrice PaperGeometry VectorRisk
open scoped Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G]

theorem unrestricted_limit (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)
    (hdet : (headMap O).toLinearMap.ker≤(headMap T).toLinearMap.ker) {ν : ℝ} (hν : 0≤ν) :
    Tendsto (fun δ => VectorRisk.risk (c.K δ) O T (ν*δ)/δ) (𝓝[>] 0) (𝓝 (unrestrictedCoefficient c O T ν)) :=
  tendsto_order.mpr ⟨fun _ => unrestricted_lower_eventually c O T hdet hν,
    fun _ => unrestricted_upper_eventually c O T hdet hν⟩

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

/-- Both normalized risks for the original model, the bounds on the limiting coefficients,
and a maximum certified by at most dim(G)+1 states from a single limiting fiber. -/
theorem fixed_experiment_limits (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k j : Fin n) (idx : ι ⊕ κ ≃ Fin n)
    (hi : ∀ i,idx (.inl i) ≤ k) (hj : ∀ i,j ≤ idx (.inr i)) (hkj : k<j)
    {M ν : ℝ} (hM : 0<M) (hg : a j<a k) (hν : 0≤ν)
    (O : Space n →L[ℝ] N) (T : Space n →L[ℝ] G) :
    let c := covarianceGeometry hA hf k j idx hi hj hkj hM hg
    let e := frameSplit hf.1 idx
    let O' := O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let T' := T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (headMap O').toLinearMap.ker ≤ (headMap T').toLinearMap.ker →
    Tendsto (fun δ => VectorRisk.risk (covarianceClass A k δ M) O T (ν*δ)/δ)
      (𝓝[>] 0) (𝓝 (unrestrictedCoefficient c O' T' ν)) ∧
    Tendsto (fun δ => VectorRisk.linearRisk (covarianceClass A k δ M) O T (ν*δ)/δ)
      (𝓝[>] 0) (𝓝 (linearCoefficient c O' T' ν)) ∧
    kernelCoefficient c O' T' ν≤unrestrictedCoefficient c O' T' ν ∧
    unrestrictedCoefficient c O' T' ν≤linearCoefficient c O' T' ν ∧
    ∃ uv : N×N, ∃ p : Fin (Module.finrank ℝ G+1) → Witness (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) N,
      (∀ i, p i∈budget c ν ∧ (coordinates O' T' (p i)).1=uv) ∧
      fiberRadius (range (fun i => centered O' T' (evaluate (p i))))=unrestrictedCoefficient c O' T' ν ∧
      ∀ uv' : N×N, (∃ z,(uv',z)∈limitingRelation c O' T' ν) →
        fiberRadius {z | (uv',z)∈limitingRelation c O' T' ν}≤unrestrictedCoefficient c O' T' ν := by
  dsimp only
  intro hdet
  let c := covarianceGeometry hA hf k j idx hi hj hkj hM hg
  refine ⟨?_,covariance_linear_limit hA hf k j idx hi hj hkj hM hg hν O T hdet,
    (coefficient_comparisons c _ _ hν).1,(coefficient_comparisons c _ _ hν).2,limiting_certificate c _ _ hν⟩
  have h := unrestricted_limit c _ _ hdet hν
  simpa only [c,covarianceGeometry,risk_image] using h

end Paper.FixedExperiment
