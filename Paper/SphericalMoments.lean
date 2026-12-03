import Paper.SphericalConstant
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

/-! Radial factors in the first and second spherical moments of Proposition 6.1. -/
noncomputable section
namespace Paper
open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace ENNReal

private theorem radial_gaussian_integral (n k : ℕ) :
    (∫ r : Ioi (0:ℝ), (r.val^k * exp (-r.val^2)) ∂Measure.volumeIoiPow n) =
      (1/2:ℝ) * Gamma (((n:ℝ) + k + 1)/2) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const n |>.real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun a : ℝ => Real.toNNReal (a^n) • (a^k * exp (-a^2)))]
  have h := integral_rpow_mul_exp_neg_rpow (by norm_num : 0 < (2:ℝ))
    (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg (n+k)))
  rw [← Nat.cast_add]
  convert h using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.le _),smul_eq_mul,
    Real.rpow_natCast,Real.rpow_two,pow_add,mul_assoc]

/-- Euclidean Gaussian integrals of a positively homogeneous function separate
into its spherical integral and an explicit gamma factor. -/
theorem spherical_gaussian_moment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (F : E → ℝ) (k : ℕ)
    (hom : ∀ (r : ℝ), 0 < r → ∀ u : sphere (0:E) 1, F (r • u.val) = r^k * F u.val) :
    (∫ x : E, F x * exp (-‖x‖^2) ∂μ) =
    (∫ u : sphere (0:E) 1, F u.val ∂μ.toSphere) *
      ((1/2:ℝ) * Gamma (((Module.finrank ℝ E:ℝ)+k)/2)) := by
  let e := homeomorphUnitSphereProd E
  let G := fun (z : sphere (0:E) 1 × Ioi (0:ℝ)) => F z.1.val * (z.2.val^k * exp (-z.2.val^2))
  have hp := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) G
  have eqn (x : ({(0:E)}ᶜ : Set E)) :
      G (e x) = F x.val * exp (-‖x.val‖^2) := by
    have h := hom (e x).2.val (e x).2.property (e x).1
    have he : (e x).2.val • (e x).1.val = x.val := by
      exact congrArg Subtype.val (e.symm_apply_apply x)
    rw [he] at h
    dsimp only [G]
    have hrad : (e x).2.val = ‖x.val‖ := by simp [e]
    rw [h,hrad]; ring
  calc
    _ = ∫ x : ({(0:E)}ᶜ : Set E), F x.val * exp (-‖x.val‖^2) ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun x : E => F x * exp (-‖x‖^2)), restrict_compl_singleton]
    _ = ∫ z, G z ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      rw [← hp]
      exact integral_congr_ae (.of_forall fun x => (eqn x).symm)
    _ = _ := by
      rw [show (∫ z, G z ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) = _
        from integral_prod_mul (fun u : sphere (0:E) 1 => F u.val)
          (fun r : Ioi (0:ℝ) => r.val^k * exp (-r.val^2)),radial_gaussian_integral]
      rw [Nat.cast_sub (by have := Module.finrank_pos (R := ℝ) (M := E); omega)]
      push_cast
      congr 3; ring

/-- Normalize spherical area and cancel the radial factors in the Gaussian
first and second moments. -/
theorem sphere_probability_of_gaussian {p : ℕ} (hp : 0 < p)
    (habs : ∀ x : EuclideanSpace ℝ (Fin p),
      (∫ z, exp (-‖z‖^2) * |⟪z,x⟫|) =
        (∫ z : EuclideanSpace ℝ (Fin p), exp (-‖z‖^2)) * ‖x‖ / sqrt π)
    (hbilin : ∀ x y : EuclideanSpace ℝ (Fin p),
      (∫ z, exp (-‖z‖^2) * (⟪z,x⟫ * ⟪z,y⟫)) =
        (∫ z : EuclideanSpace ℝ (Fin p), exp (-‖z‖^2)) * ⟪x,y⟫ / 2) :
    ∃ ν : Measure (sphere (0 : EuclideanSpace ℝ (Fin p)) 1), IsProbabilityMeasure ν ∧
      (∀ x y : EuclideanSpace ℝ (Fin p), (p:ℝ) * (∫ u, ⟪u.val,x⟫*⟪u.val,y⟫ ∂ν) = ⟪x,y⟫) ∧
      (∀ x : EuclideanSpace ℝ (Fin p), (p:ℝ) * (∫ u, |⟪u.val,x⟫| ∂ν) = sphericalConstant p * ‖x‖) := by
  let E := EuclideanSpace ℝ (Fin p)
  have : NeZero p := ⟨hp.ne'⟩
  let σ := (volume : Measure E).toSphere
  have hs : σ ≠ 0 := Measure.toSphere_ne_zero volume
  have : NeZero σ := ⟨hs⟩
  have mass := measureReal_univ_pos (μ := σ)
  let ν := (σ univ)⁻¹ • σ
  have hav (f : sphere (0:E) 1 → ℝ) :
      (∫ u, f u ∂ν) = (σ.real univ)⁻¹ * ∫ u, f u ∂σ := by
    simp [ν,integral_smul_measure,measureReal_def]
  have base := spherical_gaussian_moment (volume : Measure E) (fun _ => 1) 0 (by simp)
  have dim : Module.finrank ℝ E = p := finrank_euclideanSpace_fin
  simp only [dim, Nat.cast_zero, add_zero, one_mul, integral_const, smul_eq_mul, mul_one] at base
  change (∫ z : E, exp (-‖z‖^2)) = σ.real univ * (1/2 * Gamma ((p:ℝ)/2)) at base
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have g0 := Gamma_pos_of_pos (show 0 < (p:ℝ)/2 by positivity)
  have g1 := Gamma_pos_of_pos (show 0 < ((p:ℝ)+1)/2 by positivity)
  refine ⟨ν,⟨?_⟩,?_,?_⟩
  · exact (show (σ univ)⁻¹ * σ univ = 1 from
      ENNReal.inv_mul_cancel (fun h => hs (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _))
  · intro x y
    have a := spherical_gaussian_moment (volume : Measure E) (fun z => ⟪z,x⟫*⟪z,y⟫) 2
      (by intro r hr u; simp only [real_inner_smul_left]; ring)
    rw [dim] at a
    simp only [Nat.cast_ofNat] at a
    rw [show ((p:ℝ)+2)/2=(p:ℝ)/2+1 by ring, Gamma_add_one (by positivity)] at a
    have b := hbilin x y
    rw [base] at b
    simp_rw [mul_comm (exp _) _] at b
    change (∫ z : E, ⟪z,x⟫*⟪z,y⟫ * exp (-‖z‖^2)) = _ at b
    rw [a] at b
    rw [hav]
    field_simp [mass.ne']
    nlinarith [mul_left_cancel₀ g0.ne' (b := (p:ℝ) * (∫ u, ⟪u.val,x⟫*⟪u.val,y⟫ ∂σ))
      (c := σ.real univ * ⟪x,y⟫) (by linear_combination 4*b)]
  · intro x
    have a := spherical_gaussian_moment (volume : Measure E) (fun z => |⟪z,x⟫|) 1
      (by intro r hr u; simp [real_inner_smul_left,abs_mul,abs_of_pos hr])
    rw [dim] at a
    simp only [Nat.cast_one] at a
    have b := habs x
    rw [base] at b
    simp_rw [mul_comm (exp _) _] at b
    rw [a] at b
    rw [hav,sphericalConstant]
    field_simp [mass.ne',g1.ne',(sqrt_pos.mpr pi_pos).ne'] at b ⊢
    linear_combination b

end Paper
