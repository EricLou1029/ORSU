import Paper.GaussianExcess
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-! Coordinate clipping and L² bounds for the sum of squared residuals in each block. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def clip (b x : ℝ) := max (-b) (min b x)

theorem abs_sub_clip {b : ℝ} (hb : 0≤b) (x : ℝ) : |x-clip b x|=excess b x := by
  rcases le_total x (-b) with h | h
  · simp [clip,excess,min_eq_right (by linarith : x≤b),max_eq_left h,abs_of_nonpos (by linarith : x≤0),
      abs_of_nonpos (by linarith : x+b≤0),max_eq_left (by linarith : 0≤ -x-b)]; ring
  · rcases le_total b x with k | k
    · simp [clip,excess,min_eq_left k,max_eq_right (by linarith : -b≤b),abs_of_nonneg (hb.trans k),abs_of_nonneg (sub_nonneg.mpr k),max_eq_left (sub_nonneg.mpr k)]
    · have ha := (abs_le.mpr ⟨h,k⟩)
      simp [clip,excess,min_eq_right k,max_eq_right h,max_eq_right (sub_nonpos.mpr ha)]

theorem excess_scale {t : ℝ} (ht : 0≤t) (b x : ℝ) : excess (b*t) (t*x)=t*excess b x := by
  unfold excess
  rw [abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht,mul_zero,mul_sub,mul_comm t b]

theorem scaled_law (v : ℝ≥0) :
    HasLaw (fun x : ℝ => Real.sqrt v*x) (gaussianReal 0 v) (gaussianReal 0 1) := by
  refine ⟨by fun_prop,?_⟩
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1; exact NNReal.eq (Real.sq_sqrt v.2)

theorem gaussian_excess_moments {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {b : ℝ} (hb : 0≤b) :
    (∫ ω, excess (b*Real.sqrt v) (X ω)^2 ∂P) ≤ Real.exp (-b^2/2)*v ∧
    (∫ ω, excess (b*Real.sqrt v) (X ω)^4 ∂P) ≤ 3*Real.exp (-b^2/2)*v^2 := by
  have moment (p : ℕ) :
      (∫ ω, excess (b*Real.sqrt v) (X ω)^p ∂P) =
        (Real.sqrt v)^p*(∫ x, excess b x^p ∂gaussianReal 0 1) := by
    let f := fun x => excess (b*Real.sqrt v) x^p
    have hf : Continuous f := by dsimp [f,excess]; fun_prop
    change (∫ ω, (f ∘ X) ω ∂P)=_
    rw [hX.integral_comp hf.aestronglyMeasurable,←(scaled_law v).integral_comp hf.aestronglyMeasurable]
    simp only [Function.comp_def,f,excess_scale (Real.sqrt_nonneg _),mul_pow,integral_const_mul]
  rw [moment 2,moment 4,show (Real.sqrt v)^4=((Real.sqrt v)^2)^2 by ring]
  simp only [Real.sq_sqrt (show (0:ℝ)≤v by positivity)]
  exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left (standard_excess_second hb) v.2,
    by simpa [mul_comm,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left (standard_excess_fourth hb) (sq_nonneg (v:ℝ))⟩

theorem gaussian_residual_sq_memLp {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {b : ℝ} (hb : 0≤b) : MemLp (fun ω => excess (b*Real.sqrt v) (X ω)^2) 2 P := by
  have hXm := hX.aemeasurable
  have hf : MemLp X 4 P := by
    have m := memLp_id_gaussianReal' (μ:=0) (v:=v) 4 (by norm_num)
    rw [←hX.map_eq] at m
    exact m.comp_of_map hXm
  have int := hf.integrable_norm_pow (p:=4) (by decide)
  have hm : AEStronglyMeasurable (fun ω => excess (b*Real.sqrt v) (X ω)^2) P := by
    unfold excess; fun_prop
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply int.mono' (hm.pow 2)
  filter_upwards with ω
  change |(excess (b*Real.sqrt v) (X ω)^2)^2|≤|X ω|^4
  rw [abs_of_nonneg (sq_nonneg _),←pow_mul]
  change (excess _ _)^4≤|X ω|^4
  apply pow_le_pow_left₀ (excess_nonneg ..)
  exact max_le (by have := mul_nonneg hb (Real.sqrt_nonneg (v:ℝ)); linarith) (abs_nonneg _)

theorem lpNorm_two {Y : Ω → ℝ} (hm : AEStronglyMeasurable Y P) :
    lpNorm Y 2 P = Real.sqrt (∫ ω, (Y ω)^2 ∂P) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm]
  simp [Real.sqrt_eq_rpow,Real.norm_eq_abs]

theorem gaussian_squared_residual {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    {b : ℝ} (hb : 0≤b) :
    lpNorm (fun ω => excess (b*Real.sqrt v) (X ω)^2) 2 P ≤ Real.sqrt 3*Real.exp (-b^2/4)*v := by
  rw [lpNorm_two (gaussian_residual_sq_memLp hX hb).aestronglyMeasurable]
  have eq (ω) : (excess (b*Real.sqrt v) (X ω)^2)^2=excess (b*Real.sqrt v) (X ω)^4 := by ring
  simp_rw [eq]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),←Real.exp_nat_mul]
  have h := (gaussian_excess_moments hX hb).2
  convert h using 2; norm_num; ring

/-- No independence between coordinate residuals is required, including
when some of the marginal Gaussian variances vanish. -/
theorem block_squared_residual {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) (v : ι → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) {b : ℝ} (hb : 0≤b) :
    lpNorm (fun ω => ∑ i, (X i ω-clip (b*Real.sqrt (v i)) (X i ω))^2) 2 P ≤
      Real.sqrt 3*Real.exp (-b^2/4)*∑ i, (v i:ℝ) := by
  let Y := fun i ω => excess (b*Real.sqrt (v i)) (X i ω)^2
  have h (i ω) : (X i ω-clip (b*Real.sqrt (v i)) (X i ω))^2 = Y i ω := by
    rw [←sq_abs,abs_sub_clip (mul_nonneg hb (Real.sqrt_nonneg _))]
  simp_rw [h]
  rw [show (fun ω => ∑ i, Y i ω)=∑ i, Y i by funext ω; simp]
  calc _ ≤ ∑ i, lpNorm (Y i) 2 P := lpNorm_sum_le (fun i _ => gaussian_residual_sq_memLp (hX i) hb) (by norm_num)
       _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => gaussian_squared_residual (hX i) hb)
end Paper.GaussianClip


