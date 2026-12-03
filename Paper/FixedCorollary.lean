import Paper.FixedEquality

/-! Corollary 11.6, for both alternatives in the original spectrally defined experiment. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Filter ScalarPrice PaperGeometry
open scoped Topology
variable {n r s : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
  {N G : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G] [BorelSpace G]

theorem first_order_equality (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k j : Fin n) (idx : Fin r ⊕ Fin s ≃ Fin n)
    (hi : ∀ i,idx (.inl i) ≤ k) (hj : ∀ i,j ≤ idx (.inr i)) (hkj : k<j)
    {M ν : ℝ} (hM : 0<M) (hg : a j<a k) (hν : 0≤ν)
    (O : Space n →L[ℝ] N) (T : Space n →L[ℝ] G) :
    let c := covarianceGeometry hA hf k j idx hi hj hkj hM hg
    let e := frameSplit hf.1 idx
    let O' := O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let T' := T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (headMap O').toLinearMap.ker ≤ (headMap T').toLinearMap.ker →
    (Module.finrank ℝ G=1 ∨ Function.Surjective (headMap O')) →
    unrestrictedCoefficient c O' T' ν=kernelCoefficient c O' T' ν ∧
    linearCoefficient c O' T' ν=kernelCoefficient c O' T' ν ∧
    (0<kernelCoefficient c O' T' ν →
      Tendsto (fun δ => VectorRisk.linearRisk (covarianceClass A k δ M) O T (ν*δ)/
        VectorRisk.risk (covarianceClass A k δ M) O T (ν*δ)) (𝓝[>] 0) (𝓝 1)) ∧
    (kernelCoefficient c O' T' ν=0 → ∀ δ, 0<δ → 2*δ<a k-a j →
      VectorRisk.linearRisk (covarianceClass A k δ M) O T (ν*δ)=0 ∧
      VectorRisk.risk (covarianceClass A k δ M) O T (ν*δ)=0) := by
  dsimp only
  intro hdet alternative
  let c := covarianceGeometry hA hf k j idx hi hj hkj hM hg
  let e := frameSplit hf.1 idx
  let O' := O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T' := T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : linearCoefficient c O' T' ν=kernelCoefficient c O' T' ν := by
    rcases alternative with one|surj
    · apply one_dimensional_linear_eq_kernel c O' T' hν _ one
      apply tail_convex c (fun i => a (idx (.inl i))) (fun i => a (idx (.inr i))) rfl rfl
      exact fun i y => ((hf.2.1 (hj y)).trans_lt hg).trans_le (hf.2.1 (hi i))
    · exact surjective_linear_eq_kernel c O' T' hν surj
  obtain ⟨eq,tend,zero⟩ := equality_consequences c O' T' hν hdet he
  refine ⟨eq,he,?_,?_⟩
  · intro hp; simpa only [c,O',T',e,covarianceGeometry,linearRisk_image,risk_image] using tend hp
  · intro hz δ hd hc
    simpa only [c,O',T',e,covarianceGeometry,linearRisk_image,risk_image] using zero hz δ hd hc

end Paper.FixedExperiment
