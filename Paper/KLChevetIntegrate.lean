import Paper.KLChevetEntries
import Mathlib.MeasureTheory.Integral.Prod

/-! Product integrability, the factor two in symmetrized cross terms, and
Fubini in the order needed for the conditional Chevet estimate. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Real
attribute [local instance 2000] dualTopology operatorTopology
variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem rawCross_integrable (μ : Measure E) [IsGaussian μ] (u : Fin m → StrongDual ℝ E) :
    let ν := Measure.pi fun _ : Fin n => μ
    Integrable (fun z : (Fin n → E) × (Fin n → E) => rawCross u z.1 z.2) (ν.prod ν) := by
  intro ν
  have coord (i : Fin m) (k : Fin n) : Integrable (fun x : Fin n → E => u i (x k)) ν :=
    (measurePreserving_eval (fun _ : Fin n => μ) k).integrable_comp_of_integrable
      (IsGaussian.integrable_dual μ (u i))
  apply Integrable.of_eval
  intro i
  apply Integrable.of_eval
  intro j
  exact integrable_finsetSum Finset.univ (fun k _ => (coord i k).mul_prod (coord j k))

theorem integral_rawCross_norm (μ : Measure E) [IsGaussian μ] (u : Fin m → StrongDual ℝ E) :
    let ν := Measure.pi fun _ : Fin n => μ
    (∫ z : (Fin n → E) × (Fin n → E), ‖rawCross u z.1 z.2‖ ∂ν.prod ν) =
      ∫ y, ∫ x, ‖rawCross u x y‖ ∂ν ∂ν :=
  integral_prod_symm _ (rawCross_integrable μ u).norm

theorem integral_entries_cross_add_le (μ : Measure E) [IsGaussian μ] (u : Fin m → StrongDual ℝ E) :
    let ν := Measure.pi fun _ : Fin n => μ
    (∫ z : (Fin n → E) × (Fin n → E), ‖entries u (cross z.1 z.2 + cross z.2 z.1)‖ ∂ν.prod ν)
      ≤ (2 / (n : ℝ)) * ∫ z : (Fin n → E) × (Fin n → E), ‖rawCross u z.1 z.2‖ ∂ν.prod ν := by
  intro ν
  let F := fun z : (Fin n → E) × (Fin n → E) => rawCross u z.1 z.2
  have hi : Integrable F (ν.prod ν) := rawCross_integrable μ u
  have hs : Integrable (fun z => F z.swap) (ν.prod ν) := hi.swap
  have norm_swap := integral_prod_swap (μ:=ν) (ν:=ν) (fun z => ‖F z‖)
  have lin (z : (Fin n → E) × (Fin n → E)) :
      ‖entries u (cross z.1 z.2 + cross z.2 z.1)‖ = (n:ℝ)⁻¹ * ‖F z+F z.swap‖ := by
    rw [map_add,entries_cross,entries_cross,←smul_add,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    rfl
  simp_rw [lin]
  rw [integral_const_mul]
  have triangle := integral_mono (hi.add hs).norm (hi.norm.add hs.norm)
      (fun z => norm_add_le (F z) (F z.swap))
  change (∫ z, ‖F z+F z.swap‖ ∂ν.prod ν) ≤ ∫ z, ‖F z‖ + ‖F z.swap‖ ∂ν.prod ν at triangle
  rw [integral_add hi.norm hs.norm] at triangle
  change (∫ z, ‖F z.swap‖ ∂ν.prod ν) = (∫ z, ‖F z‖ ∂ν.prod ν) at norm_swap
  rw [norm_swap] at triangle
  calc
    _ ≤ (n:ℝ)⁻¹ * ((∫ z, ‖F z‖ ∂ν.prod ν) + ∫ z, ‖F z‖ ∂ν.prod ν) :=
      mul_le_mul_of_nonneg_left triangle (by positivity)
    _ = _ := by change _ = 2/(n:ℝ) * ∫ z, ‖F z‖ ∂ν.prod ν; ring

end Paper.KLCovariance
