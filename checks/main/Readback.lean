import Paper
open Paper ScalarPrice Set Matrix MeasureTheory ProbabilityTheory
open Paper.ExactLifts
open scoped Pointwise RealInnerProductSpace BigOperators
noncomputable section

namespace FreshMiddle

-- Use ordinary positive dimensions and an existential zero column, as in §9.
theorem cauchy_from_source {s r : ℕ} (hs : 0 < s) (g : Vec s) (a : Vec r)
    (hg : ∀ j, 0 < g j) (ha : ∀ i, 0 ≤ a i) (hz : ∃ i, a i = 0)
    (μ : Measure (Space s)) [IsGaussian μ] (center : ∫ x, x ∂μ = 0) :
    let B := Paper.Threshold.cauchy g a
    Real.sqrt (∫ x : Space s, (gauge (schurBody B) x.ofLp)^2 ∂μ) ≤
      min ‖Paper.Threshold.schurMultiplier B‖
        (1 + 2 * Real.sqrt (Real.log (4^4 * (2 * Real.pi^2 * Real.sqrt 195) *
          (1 + 2 * Real.log (Real.pi * (‖Paper.Threshold.schurMultiplier B‖ + 3)))))) *
      gauge (schurBody B) (fun i => Real.sqrt (∫ x : Space s, (x i)^2 ∂μ)) := by
  obtain ⟨i, hi⟩ := hz
  exact Paper.GaussianClip.cauchy_gaussian_measure g a hg ha ⟨0,hs⟩ i hi μ center

-- Read the two different SDP certificates with the actual block matrices.
theorem lift_literal {r s : ℕ} (D : Mat s r) {ρ M : ℝ} (hρ : 0 < ρ) (hm : 0 < M)
    (z : Vec s) :
    (z ∈ (ρ*M) • schurBody D ↔
      ∃ u : Vec r, (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ M^2 ∧ ∃ W : Mat s r,
        (fromBlocks (ρ^2 • (1 : Mat s s)) W Wᴴ (diagonal u)).PosSemidef ∧
        ∀ j, D j ⬝ᵥ W j = z j) ∧
    (z ∈ (ρ*M) • schurBody D ↔
      ∃ u : Vec r, (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ M^2 ∧ ∃ Q : Fin s → Mat r r,
        (∀ j, (Q j).PosSemidef) ∧ ((ρ^2) • diagonal u - ∑ j, Q j).PosSemidef ∧
          ∀ j, (z j)^2 ≤ D j ⬝ᵥ (Q j) *ᵥ D j) := by
  have h := exact_lifts D hρ hm
  exact ⟨h.2.2.2.2.1 z,h.2.2.2.2.2 z⟩

-- Construct the nominal eigenframe in Theorem 7.1 from the positive semidefinite operator A.
theorem vector_outer_from_psd {n : ℕ} (A : Endom n) (hA : A.IsPositive)
    (k : Fin n) {δ M : ℝ} (hd : 0 ≤ δ) (hm : 0 ≤ M) :
    ∃ (v : Fin n → Space n) (a : Fin n → ℝ) (hf : OrderedFrame A v a) (C : Set (Space n)),
      JointOuter.spectralSDP C v hf.1 a k δ M ∧ IsCompact C ∧ Convex ℝ C ∧
      JointOuter.nominalSolid C v ∧ Convex ℝ (JointOuter.nominalSquares v '' C) ∧
      convexHull ℝ (covarianceClass A k δ M) ⊆ C ∧
      C ⊆ (2*Real.sqrt 5) • halfDiff (covarianceClass A k δ M) ∧
      C ⊆ (3:ℝ) • convexHull ℝ (covarianceClass A k δ M) := by
  let S := hA.toLinearMap.isSymmetric
  have dim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have hf : OrderedFrame A (S.eigenvectorBasis dim) (S.eigenvalues dim) :=
    ⟨(S.eigenvectorBasis dim).orthonormal, S.eigenvalues_antitone dim, S.apply_eigenvectorBasis dim⟩
  exact ⟨_,_,hf,JointOuter.joint_outer_vector hA hf k hd hm⟩

-- With k=1 the source takes a 2x2 matrix. The alternate Gram witness
-- already differs at the first diagonal entry, though it yields the same bound.
theorem alternative_diagonal :
    ∃ Y : Mat 2 2, contraction Y 1 ∧ Y 0 0 = 2 / Real.pi ∧ Y 0 0 ≠ 0 := by
  have hd := Paper.TriangularLower.gram_lower (k := 2) (i := 0) (j := 0) (le_refl _)
  simp at hd
  exact ⟨_,Paper.TriangularLower.test_contraction 2,hd, hd ▸ div_ne_zero (by norm_num) Real.pi_ne_zero⟩

#print axioms cauchy_from_source
#print axioms lift_literal
#print axioms vector_outer_from_psd
#print axioms alternative_diagonal
end FreshMiddle
