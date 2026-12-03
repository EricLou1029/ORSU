import Paper.Model
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Euclidean Gaussian integrals used to identify normalized sphere moments. -/
noncomputable section
namespace Paper
open ScalarPrice Set MeasureTheory Real
open scoped RealInnerProductSpace

private def weight (t : ℝ) := exp (-t^2)

private theorem weight_mass : ∫ t : ℝ, weight t = √π := by
  simpa [weight] using (integral_gaussian 1)

private theorem even_integral {f : ℝ → ℝ} (hi : Integrable f) (he : ∀ t, f (-t) = f t) :
    ∫ t : ℝ, f t = 2*∫ t in Ioi (0:ℝ), f t := by
  have en : ∫ t in Iic (0:ℝ), f t = ∫ t in Ioi (0:ℝ), f t := by
    calc _ = ∫ t in Ioi (0:ℝ), f (-t) := by simp
         _ = _ := by simp_rw [he]
  rw [←integral_add_compl measurableSet_Ioi hi,compl_Ioi,en,two_mul]

private theorem weight_abs : ∫ t : ℝ, weight t * |t| = 1 := by
  have hi := (integrable_rpow_mul_exp_neg_mul_sq (b:=1) (s:=1) (by norm_num) (by norm_num)).norm
  have habs : Integrable (fun t : ℝ => weight t*|t|) := by
    simpa [weight,Real.norm_eq_abs,abs_mul,mul_comm] using hi
  rw [even_integral habs (by intro t; simp [weight])]
  have half := integral_rpow_mul_exp_neg_rpow (p:=2) (q:=1) (by norm_num) (by norm_num)
  have eq : ∫ t in Ioi (0:ℝ), weight t*|t| = ∫ t in Ioi (0:ℝ), t*exp (-t^2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht; dsimp only; rw [abs_of_pos (mem_Ioi.mp ht),weight,mul_comm]
  rw [eq]
  norm_num [Real.rpow_two] at half
  linarith

private theorem weight_sq : ∫ t : ℝ, weight t * t^2 = √π/2 := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (b:=1) (s:=2) (by norm_num) (by norm_num)
  have hs : Integrable (fun t : ℝ => weight t*t^2) := by
    simpa [weight,Real.rpow_two,mul_comm] using hi
  rw [even_integral hs (by intro t; simp [weight])]
  have half := integral_rpow_mul_exp_neg_rpow (p:=2) (q:=2) (by norm_num) (by norm_num)
  rw [show ((2:ℝ)+1)/2=1/2+1 by ring, Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq] at half
  simp only [Real.rpow_two] at half
  simp only [weight,mul_comm (exp _) (_^2)]
  linarith

private theorem weight_prod {n : ℕ} (z : Space n) :
    exp (-‖z‖^2) = ∏ j, weight (z j) := by
  simp only [EuclideanSpace.real_norm_sq_eq,←Finset.sum_neg_distrib,Real.exp_sum,weight]

private theorem coordinate_integral {n : ℕ} (i : Fin n) (f : ℝ→ℝ) :
    (∫ z : Space n, exp (-‖z‖^2)*f (z i)) =
      (∫ t : ℝ, weight t*f t)*(∏ _j ∈ Finset.univ.erase i, √π) := by
  classical
  let F := fun (j : Fin n) (t : ℝ) => weight t * (if j=i then f t else 1)
  have fact (z : Space n) : exp (-‖z‖^2)*f (z i) = ∏ j, F j (z j) := by
    rw [weight_prod]
    simp only [F,Finset.prod_mul_distrib]; simp
  simp_rw [fact]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ z : Fin n → ℝ, ∏ j, F j (z j)) = _
  rw [integral_fintype_prod_volume_eq_prod,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [F]
  · apply Finset.prod_congr rfl; intro j hj
    simp [F,(Finset.mem_erase.mp hj).1,weight_mass]

theorem euclidean_gaussian_mass (n : ℕ) :
    (∫ z : Space n, exp (-‖z‖^2)) = (√π)^n := by
  simp_rw [weight_prod]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  change (∫ z : Fin n → ℝ, ∏ j, weight (z j)) = _
  simp [integral_fintype_prod_volume_eq_prod,weight_mass]

private theorem gaussian_rotate {n : ℕ} (x : Space (n+1)) (f : ℝ→ℝ) :
    (∫ z : Space (n+1), exp (-‖z‖^2)*f ⟪z,x⟫) =
      ∫ z : Space (n+1), exp (-‖z‖^2)*f (‖x‖*z 0) := by
  let y : Space (n+1) := EuclideanSpace.single 0 ‖x‖
  let R := (Submodule.span ℝ ({y-x}:Set (Space (n+1)))).orthogonal.reflection
  have hr : R y=x := Submodule.reflection_sub (by simp [y])
  have dot (z) : ⟪R z,x⟫=‖x‖*z 0 := calc
    _ = ⟪R z,R y⟫ := congrArg (fun q => ⟪R z,q⟫) hr.symm
    _ = ⟪z,y⟫ := R.inner_map_map _ _
    _ = _ := by simp [y,EuclideanSpace.inner_single_right]
  rw [←R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by simp [dot])

/-- First absolute moment of every linear coordinate for the unnormalized
Gaussian weight exp(−‖z‖²) on Euclidean volume. -/
theorem gaussian_abs_inner_integral {n : ℕ} (x : Space n) :
    (∫ z : Space n, exp (-‖z‖^2)*|⟪z,x⟫|) =
      (∫ z : Space n, exp (-‖z‖^2))*‖x‖/√π := by
  cases n with
  | zero => simp [Subsingleton.elim x 0]
  | succ n =>
    rw [gaussian_rotate x abs,coordinate_integral 0 (fun t => |‖x‖*t|)]
    have mass := coordinate_integral (0 : Fin (n+1)) (fun _ => 1)
    simp only [mul_one,weight_mass] at mass
    simp only [abs_mul,abs_norm]
    simp_rw [mul_left_comm (weight _) ‖x‖]
    rw [integral_const_mul,weight_abs,mass]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- Second moment in a single Euclidean direction. -/
theorem gaussian_sq_inner_integral {n : ℕ} (x : Space n) :
    (∫ z : Space n, exp (-‖z‖^2)*⟪z,x⟫^2) =
      (∫ z : Space n, exp (-‖z‖^2))*‖x‖^2/2 := by
  cases n with
  | zero => simp [Subsingleton.elim x 0]
  | succ n =>
    rw [gaussian_rotate x (fun t => t^2),coordinate_integral 0 (fun t => (‖x‖*t)^2)]
    have mass := coordinate_integral (0 : Fin (n+1)) (fun _ => 1)
    simp only [mul_one,weight_mass] at mass
    simp_rw [mul_pow, mul_left_comm (weight _) (‖x‖^2)]
    rw [integral_const_mul,weight_sq,mass]; ring

theorem gaussian_sq_inner_integrable {n : ℕ} (x : Space n) :
    Integrable (fun z : Space n => exp (-‖z‖^2)*⟪z,x⟫^2) := by
  by_cases h : x=0
  · simp [h]
  by_contra bad
  have e := gaussian_sq_inner_integral x
  rw [integral_undef bad,euclidean_gaussian_mass] at e
  have hp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hx := norm_pos_iff.mpr h
  have pos : 0 < (√π)^n*‖x‖^2/2 := by positivity
  exact pos.ne' e.symm

theorem gaussian_abs_inner_integrable {n : ℕ} (x : Space n) :
    Integrable (fun z : Space n => exp (-‖z‖^2)*|⟪z,x⟫|) := by
  by_cases h : x=0
  · simp [h]
  by_contra bad
  have e := gaussian_abs_inner_integral x
  rw [integral_undef bad,euclidean_gaussian_mass] at e
  have hp : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hx := norm_pos_iff.mpr h
  have pos : 0 < (√π)^n*‖x‖/√π := by positivity
  exact pos.ne' e.symm

/-- The unnormalized Gaussian mixed second moment obtained by polarization. -/
theorem gaussian_inner_mul_inner_integral {n : ℕ} (x y : Space n) :
    (∫ z : Space n, exp (-‖z‖^2)*(⟪z,x⟫*⟪z,y⟫)) =
      (∫ z : Space n, exp (-‖z‖^2))*⟪x,y⟫/2 := by
  have ident (z : Space n) :
      exp (-‖z‖^2)*(⟪z,x⟫*⟪z,y⟫) =
        (1/4:ℝ)*(exp (-‖z‖^2)*⟪z,x+y⟫^2-exp (-‖z‖^2)*⟪z,x-y⟫^2) := by
    rw [inner_add_right,inner_sub_right]; ring
  simp_rw [ident]
  rw [integral_const_mul,integral_sub (gaussian_sq_inner_integrable _) (gaussian_sq_inner_integrable _),
    gaussian_sq_inner_integral,gaussian_sq_inner_integral,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem gaussian_inner_mul_inner_integrable {n : ℕ} (x y : Space n) :
    Integrable (fun z : Space n => exp (-‖z‖^2)*(⟪z,x⟫*⟪z,y⟫)) := by
  have hi := ((gaussian_sq_inner_integrable (x+y)).sub (gaussian_sq_inner_integrable (x-y))).const_mul (1/4:ℝ)
  apply hi.congr
  filter_upwards with z
  simp only [Pi.sub_apply,inner_add_right,inner_sub_right]
  ring

end Paper
