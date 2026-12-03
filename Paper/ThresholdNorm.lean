import Paper.ThresholdDistance
import Paper.TriangularLower

/-! Schur multiplier norms and their comparison with the effective triangular multiplier. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts JointOuter Matrix Set
open scoped RealInnerProductSpace
variable {s r : ℕ}

theorem factor_radius_bound (D : Mat s r) (z : Space s) (hz : z.ofLp∈schurBody D) :
    ‖z‖ ≤ ‖schurMultiplier D‖ := by
  obtain ⟨Y,c,hY,hc,he⟩ := hz
  have eq : (schurMultiplier D (action Y)) c=z := by
    rw [schur_action]; exact WithLp.ofLp_injective 2 he
  rw [←eq]
  calc _ ≤ ‖schurMultiplier D (action Y)‖*‖c‖ := ContinuousLinearMap.le_opNorm _ _
       _ ≤ (‖schurMultiplier D‖*‖action Y‖)*‖c‖ := mul_le_mul_of_nonneg_right ((schurMultiplier D).le_opNorm _) (norm_nonneg _)
       _ ≤ _ := by
         have h : ‖action Y‖≤1 := hY
         simpa using mul_le_mul ((mul_le_mul_of_nonneg_left h (norm_nonneg (schurMultiplier D)))) hc (norm_nonneg _) (by positivity)

theorem one_le_multiplier (D : Mat s r) (i₀ : Fin r) (h : ∀ j, D j i₀=1) (j₀ : Fin s) :
    1 ≤ ‖schurMultiplier D‖ := by
  let z := EuclideanSpace.basisFun (Fin s) ℝ j₀
  have hz : ‖z‖=1 := (EuclideanSpace.basisFun (Fin s) ℝ).orthonormal.norm_eq_one j₀
  simpa [hz] using factor_radius_bound D z (ball_subset_schur D i₀ h z hz.le)

theorem cauchy_norm_compare (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i) :
    ‖schurMultiplier (cauchy g a)‖≤3+‖schurMultiplier (threshold g a)‖ ∧
      ‖schurMultiplier (threshold g a)‖-3≤‖schurMultiplier (cauchy g a)‖ := by
  have d := schur_distance g a hg ha
  have lhs := norm_sub_norm_le (schurMultiplier (cauchy g a)) (schurMultiplier (threshold g a))
  have rhs := norm_sub_norm_le (schurMultiplier (threshold g a)) (schurMultiplier (cauchy g a))
  rw [norm_sub_rev (schurMultiplier (threshold g a)) _] at rhs
  exact ⟨by linarith,by linarith⟩

theorem triangular_lower {k : ℕ} (hk : 0<k) :
    Sylvester.harmonicSum k/Real.pi≤‖schurMultiplier (TriangularLower.mask k)‖ := by
  apply TriangularLower.harmonic_le_triangular hk (norm_nonneg (schurMultiplier (TriangularLower.mask k)))
  intro W hW
  apply (contraction_iff_opNorm _ (norm_nonneg _)).mpr
  change ‖action ((TriangularLower.mask k).hadamard W)‖≤_
  rw [←schur_action]
  exact ((schurMultiplier _).le_opNorm _).trans <|
    mul_le_of_le_one_right (norm_nonneg _) ((contraction_iff_opNorm _ zero_le_one).mp hW)
end Paper.Threshold


