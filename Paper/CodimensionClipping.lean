import Paper.MomentGaussian
import Paper.GaussianExcess
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! RMS clipping cost for a possibly degenerate Gaussian linear functional. -/
noncomputable section
namespace Paper.Codimension
open Set ScalarPrice Target Moment MeasureTheory ProbabilityTheory
variable {m : ℕ}

def clip (a x : ℝ) : ℝ := max (-a) (min x a)

theorem abs_clip_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |clip a x| ≤ a :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem abs_residual {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |x-clip a x|=GaussianClip.excess a x := by
  by_cases h : x < -a
  · simp [clip,GaussianClip.excess,min_eq_left (show x≤a by linarith),max_eq_left h.le,
      abs_of_nonpos (show x≤0 by linarith),abs_of_nonpos (show x+a ≤ 0 by linarith),
      max_eq_left (show 0≤ -x-a by linarith)]
    <;> ring
  by_cases h' : a < x
  · simp [clip,GaussianClip.excess,min_eq_right h'.le,max_eq_right (show -a≤a by linarith),
      abs_of_nonneg (show 0≤x by linarith),abs_of_nonneg (sub_nonneg.mpr h'.le),
      max_eq_left (sub_nonneg.mpr h'.le)]
  · have hh := abs_le.mpr ⟨le_of_not_gt h,le_of_not_gt h'⟩
    simp [clip,GaussianClip.excess,min_eq_left (le_of_not_gt h'),max_eq_right (le_of_not_gt h),
      max_eq_right (sub_nonpos.mpr hh)]

theorem residual_memLp (L : Space m →L[ℝ] ℝ) (μ : Measure (Space m)) [IsGaussian μ]
    {a : ℝ} (ha : 0 ≤ a) :
    MemLp (fun x => L x-clip a (L x)) 2 μ := by
  apply (L.comp_memLp' (IsGaussian.memLp_two_id (μ := μ))).of_le
  · unfold clip; fun_prop
  · filter_upwards with x
    change |L x-clip a (L x)| ≤ |L x|
    rw [abs_residual ha]
    exact max_le (by linarith) (abs_nonneg _)

theorem lpNorm_two {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf,Real.sqrt_eq_rpow]
  norm_num

theorem gaussian_residual (L : Space m →L[ℝ] ℝ) (V : Endom m) (hp : V.IsPositive)
    {t σ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ σ) (hvar : (∫ x,(L x)^2 ∂momentGaussian V hp)=σ^2) :
    (∫ x, (L x-clip (t*σ) (L x))^2 ∂momentGaussian V hp) ≤ Real.exp (-t^2/2)*σ^2 := by
  let μ := momentGaussian V hp
  have hm : (∫ x,L x ∂μ) = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id,momentGaussian_mean,map_zero]
  have hv : Var[L; μ]=σ^2 := by
    rw [variance_eq_integral L.continuous.aemeasurable,hm]
    simpa using hvar
  have law : μ.map L = (gaussianReal 0 1).map (σ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal,hm,hv,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    simp [sq_nonneg]
  let g := fun y => (y-clip (t*σ) y)^2
  have mg : Measurable g := by dsimp [g,clip]; fun_prop
  have point (x : ℝ) : g (σ*x)=σ^2*(GaussianClip.excess t x)^2 := by
    dsimp [g]
    rw [←sq_abs,abs_residual (mul_nonneg ht hs)]
    have exc : GaussianClip.excess (t*σ) (σ*x) = σ*GaussianClip.excess t x := by
      rw [GaussianClip.excess,GaussianClip.excess,abs_mul,abs_of_nonneg hs,mul_max_of_nonneg _ _ hs,mul_sub,mul_zero,mul_comm t]
    rw [exc,mul_pow]
  calc
    _ = ∫ y,g y ∂(μ.map L) := (integral_map L.continuous.aemeasurable mg.aestronglyMeasurable).symm
    _ = ∫ x,g (σ*x) ∂gaussianReal 0 1 := by rw [law,integral_map (by fun_prop) mg.aestronglyMeasurable]
    _ = σ^2*(∫ x,(GaussianClip.excess t x)^2 ∂gaussianReal 0 1) := by simp_rw [point]; rw [integral_const_mul]
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left (GaussianClip.standard_excess_second ht) (sq_nonneg σ)

end Paper.Codimension
