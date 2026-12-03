import Paper.SharpExtension
/-! The sharp trace lower bound for the cube experiment of Proposition 11.1. -/
noncomputable section
namespace Paper.CubeRecovery
open MeasureTheory Metric ScalarPrice Finset Set
open scoped RealInnerProductSpace

theorem cube_left_inverse {s d : ℕ} (hs : 0<s) (u f : Fin d → EuclideanSpace ℝ (Fin s))
    (hu : ∀ j, ‖u j‖≤1)
    (inv : ∀ v, ∑ j, ⟪u j,v⟫ • f j=v)
    {b : ℝ} (bound : ∀ a : Fin d → ℝ, (∀ j, |a j| ≤ 1) → ‖∑ j, a j • f j‖≤b) :
    sphericalConstant s ≤ b := by
  classical
  let B := EuclideanSpace.basisFun (Fin s) ℝ
  have trace : (s:ℝ) = ∑ j, ⟪u j,f j⟫ := by
    calc (s:ℝ) = ∑ i, ⟪B i,B i⟫ := by simp [B.orthonormal.norm_eq_one]
         _ = ∑ i, ∑ j, ⟪u j,B i⟫*⟪B i,f j⟫ := by
           apply sum_congr rfl; intro i _
           exact (congrArg (fun x => ⟪B i,x⟫) (inv (B i))).symm.trans
             (by simp [inner_sum,real_inner_smul_right])
         _ = _ := by rw [sum_comm]; simp only [B.sum_inner_mul_inner]
  have s_le : (s:ℝ) ≤ ∑ j, ‖f j‖ := by
    rw [trace]; apply sum_le_sum; intro j _
    exact (real_inner_le_norm ..).trans (by simpa using mul_le_mul_of_nonneg_right (hu j) (norm_nonneg (f j)))
  obtain ⟨μ,prob,_,ha⟩ := sphere_probability_of_gaussian hs
    gaussian_abs_inner_integral gaussian_inner_mul_inner_integral
  let _ := prob
  let S := sphere (0 : EuclideanSpace ℝ (Fin s)) 1
  have integ (j : Fin d) : Integrable (fun v : S => |⟪v.val,f j⟫|) μ :=
    (continuous_subtype_val.inner continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have up (v : S) : ∑ j, |⟪v.val,f j⟫| ≤ b := by
    let a := fun j => if 0 ≤ ⟪v.val,f j⟫ then (1:ℝ) else -1
    have he (j) : |⟪v.val,f j⟫| = a j*⟪v.val,f j⟫ := by
      dsimp [a]; split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hunit : ‖v.val‖=1 := by simpa [S] using v.property
    simp_rw [he]
    calc _ = ⟪v.val,∑ j, a j • f j⟫ := by simp [inner_sum,real_inner_smul_right]
         _ ≤ _ := (real_inner_le_norm ..).trans (by rw [hunit,one_mul]; exact bound a (by intro j; simp [a]; split_ifs <;> norm_num))
  have hμ := integral_mono (integrable_finsetSum _ (fun j _ => integ j)) (integrable_const b) up
  rw [integral_finsetSum _ (fun i _ => integ i)] at hμ
  simp only [integral_const,probReal_univ,one_smul] at hμ
  have hp : 0<(s:ℝ) := by exact_mod_cast hs
  have hmul := mul_le_mul_of_nonneg_left hμ hp.le
  apply (mul_le_mul_iff_left₀ hp).mp
  calc sphericalConstant s*s ≤ sphericalConstant s*∑ j, ‖f j‖ :=
          mul_le_mul_of_nonneg_left s_le (sphericalConstant_pos hs).le
       _ = ∑ j, (s:ℝ)*∫ v, |⟪v.val,f j⟫| ∂μ := by
          rw [mul_sum]; exact sum_congr rfl (fun j _ => (ha (f j)).symm)
       _ ≤ b*s := by rw [←mul_sum,mul_comm b]; exact hmul

end Paper.CubeRecovery
