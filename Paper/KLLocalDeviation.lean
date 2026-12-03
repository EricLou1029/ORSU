import Paper.KLCovariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! A deterministic perturbation estimate for empirical covariance operators,
on the separable Banach model of Koltchinskii and Lounici. -/
noncomputable section
namespace Paper.KLCovariance
open Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
attribute [local instance 2000] dualTopology operatorTopology

private def evaluations (x : Fin n → E) (u : StrongDual ℝ E) :
    EuclideanSpace ℝ (Fin n) :=
  (√(n:ℝ))⁻¹ • WithLp.toLp 2 (fun i => u (x i))

private theorem inner_evaluations (x : Fin n → E) (u v : StrongDual ℝ E) :
    ⟪evaluations x u, evaluations x v⟫ = v (empirical x u) := by
  rw [evaluations, evaluations, real_inner_smul_left, real_inner_smul_right, ←mul_assoc,
    ←mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), empirical_apply]
  simp [PiLp.inner_apply, mul_comm]

private theorem norm_evaluations_le (x : Fin n → E) (u : StrongDual ℝ E) :
    ‖evaluations x u‖ ≤ √‖empirical x‖ * ‖u‖ := by
  have h : ‖evaluations x u‖^2 ≤ ‖u‖*(‖empirical x‖*‖u‖) := by
    rw [←real_inner_self_eq_norm_sq, inner_evaluations]
    exact (le_abs_self _).trans <| (u.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((empirical x).le_opNorm _) (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (empirical x).opNorm_nonneg]
  nlinarith only [h]

private theorem evaluations_sub (x y : Fin n → E) (u : StrongDual ℝ E) :
    evaluations (x-y) u = evaluations x u - evaluations y u := by
  ext i
  simp [evaluations, mul_sub]

/-- The local modulus depends on the actual sample covariance norms.
It controls both large and small fluctuations, without replacing the
random sublevel by a deterministic global Lipschitz constant. -/
theorem empirical_perturbation (x y : Fin n → E) :
    ‖empirical x - empirical y‖ ≤
      (√‖empirical x‖ + √‖empirical y‖) * √‖empirical (x-y)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  obtain ⟨v,hv,rep⟩ := exists_dual_vector'' ℝ ((empirical x-empirical y) u)
  have decomp : v ((empirical x-empirical y) u) =
      ⟪evaluations x u,evaluations (x-y) v⟫ +
      ⟪evaluations (x-y) u,evaluations y v⟫ := by
    simp only [evaluations_sub,inner_sub_right,inner_sub_left,
      inner_evaluations,sub_apply,map_sub]; abel
  have vr (z : Fin n → E) : ‖evaluations z v‖ ≤ √‖empirical z‖ :=
    (norm_evaluations_le z v).trans (by simpa using mul_le_mul_of_nonneg_left hv (sqrt_nonneg _))
  change v ((empirical x-empirical y) u) = ‖(empirical x-empirical y) u‖ at rep
  rw [←rep,decomp]
  calc _ ≤ ‖evaluations x u‖ * ‖evaluations (x-y) v‖ +
           ‖evaluations (x-y) u‖ * ‖evaluations y v‖ :=
            add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
       _ ≤ (√‖empirical x‖ * ‖u‖) * √‖empirical (x-y)‖ +
            (√‖empirical (x-y)‖ * ‖u‖) * √‖empirical y‖ := by
              gcongr <;> first | apply norm_evaluations_le | apply vr
       _ = _ := by ring

theorem empirical_norm_le_average_energy (x : Fin n → E) :
    ‖empirical x‖ ≤ (n:ℝ)⁻¹ * ∑ i, ‖x i‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [empirical_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum _)
  intro i _
  rw [norm_smul]
  calc ‖u (x i)‖ * ‖x i‖ ≤ (‖u‖*‖x i‖)*‖x i‖ := by gcongr; exact u.le_opNorm _
       _ = _ := by ring

/-- Taking the square root after adding the population scale gives a
global perturbation bound in the root mean square distance between samples. -/
theorem sqrt_deviation_perturbation (C : StrongDual ℝ E →L[ℝ] E) (x y : Fin n → E) :
    |√(‖C‖ + ‖empirical x-C‖) - √(‖C‖ + ‖empirical y-C‖)| ≤
       √((n:ℝ)⁻¹ * ∑ i, ‖x i-y i‖^2) := by
  let F (z : Fin n → E) := √(‖C‖ + ‖empirical z-C‖)
  have f0 (z) : 0 ≤ F z := sqrt_nonneg _
  have fsq (z) : F z ^ 2 = ‖C‖ + ‖empirical z-C‖ :=
    sq_sqrt (add_nonneg C.opNorm_nonneg (empirical z-C).opNorm_nonneg)
  have bound (z) : √‖empirical z‖ ≤ F z := by
    apply sqrt_le_sqrt
    calc _ = ‖(empirical z-C)+C‖ := by
            rw [show (empirical z-C)+C = empirical z by ext u; simp]
         _ ≤ _ := ((empirical z-C).opNorm_add_le C).trans_eq (add_comm _ _)
  let D := √((n:ℝ)⁻¹ * ∑ i, ‖x i-y i‖^2)
  have close : |‖empirical x-C‖ - ‖empirical y-C‖| ≤
      (F x + F y)*D := by
    have h := abs_norm_sub_norm_le (empirical x-C) (empirical y-C)
    rw [show (empirical x-C)-(empirical y-C) = empirical x-empirical y by ext u; simp] at h
    exact h.trans ((empirical_perturbation x y).trans
      (mul_le_mul (add_le_add (bound _) (bound _))
        (sqrt_le_sqrt (empirical_norm_le_average_energy (x-y)))
        (sqrt_nonneg _) (add_nonneg (f0 _) (f0 _))))
  change |F x - F y| ≤ D
  by_cases pos : 0 < F x + F y
  · apply le_of_mul_le_mul_right _ pos
    calc |F x - F y| * (F x+F y) = |(F x-F y)*(F x+F y)| := by
            rw [abs_mul,abs_of_pos pos]
         _ = |‖empirical x-C‖ - ‖empirical y-C‖| := by
            congr 1
            nlinarith only [fsq x, fsq y]
         _ ≤ D*(F x+F y) := close.trans_eq (mul_comm _ _)
  · rw [show F x = 0 by linarith [f0 x, f0 y], show F y = 0 by linarith [f0 x, f0 y],
      sub_zero, abs_zero]
    exact sqrt_nonneg _

end Paper.KLCovariance
