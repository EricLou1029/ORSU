import Paper.GaussianClip
/-! A shift of the Gaussian density gives the exact exponential clipping cost. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

def excess (b x : ℝ) := max (|x|-b) 0
private def pos (b x : ℝ) := max (x-b) 0

theorem excess_nonneg (b x : ℝ) : 0≤excess b x := le_max_right _ _

private theorem pos_integrable (p : ℕ) {b : ℝ} (hb : 0≤b) :
    Integrable (fun x : ℝ => pdf x*pos b x^(2*p)) := by
  apply (integrable_pdf_pow (2*p)).norm.mono'
  · dsimp [pdf,pos]; fun_prop
  · filter_upwards with x
    have hx : |pos b x|≤|x| := by
      change |max (x-b) 0|≤|x|
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self x]) (abs_nonneg _)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow]
    gcongr

private theorem split_pos (p : ℕ) (hp : 0<p) {b : ℝ} (hb : 0≤b) (x : ℝ) :
    excess b x^(2*p) = pos b x^(2*p)+pos b (-x)^(2*p) := by
  by_cases h : 0≤x
  · simp [excess,pos,abs_of_nonneg h,max_eq_right (by linarith : -x-b≤0),Nat.ne_of_gt (by omega : 0<2*p)]
  · have h' := le_of_not_ge h
    simp [excess,pos,abs_of_nonpos h',max_eq_right (by linarith : x-b≤0),Nat.ne_of_gt (by omega : 0<2*p)]

private theorem symmetry (p : ℕ) {b : ℝ} (hb : 0≤b) :
    (∫ x, pdf x*(pos b x^(2*p)+pos b (-x)^(2*p)))=2*∫ x, pdf x*pos b x^(2*p) := by
  let f := fun x : ℝ => pdf x*pos b x^(2*p)
  have eq (x) : pdf x*pos b (-x)^(2*p)=f (-x) := by simp [f,pdf_eq]
  simp_rw [mul_add,eq]
  have hi : Integrable f := pos_integrable p hb
  rw [integral_add hi (by simpa using hi.comp_neg),integral_neg_eq_self]
  ring

theorem standard_excess_moment (p : ℕ) (hp : 0<p) {b : ℝ} (hb : 0≤b) :
    (∫ x, excess b x^(2*p) ∂gaussianReal 0 1) ≤
      Real.exp (-b^2/2)*(∫ x : ℝ, x^(2*p) ∂gaussianReal 0 1) := by
  have h (t : ℝ) (ht : 0≤t) : pdf (t+b)≤Real.exp (-b^2/2)*pdf t := by
    rw [pdf_eq,pdf_eq,mul_left_comm (Real.exp _) _ _,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ht hb]
  let f := fun x : ℝ => pdf x*pos b x^(2*p)
  let g := fun x : ℝ => pdf x*pos 0 x^(2*p)
  have hi : Integrable f := pos_integrable p hb
  have gi : Integrable g := pos_integrable p le_rfl
  have bd : (∫ t, f (t+b)) ≤ ∫ t, Real.exp (-b^2/2)*g t := by
    apply integral_mono (hi.comp_add_right b) (gi.const_mul _)
    intro t
    by_cases ht : 0≤t
    · dsimp [f,g,pos]; rw [add_sub_cancel_right,sub_zero,max_eq_left ht,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (h t ht) (by positivity)
    · simp [f,g,pos,max_eq_right (le_of_not_ge ht),Nat.ne_of_gt (by omega : 0<2*p)]
  rw [integral_add_right_eq_self,integral_const_mul] at bd
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  change (∫ x, pdf x*excess b x^(2*p))≤Real.exp (-b^2/2)*(∫ x, pdf x*x^(2*p))
  have orig (x : ℝ) : x^(2*p)=pos 0 x^(2*p)+pos 0 (-x)^(2*p) := by
    simpa [excess,pow_mul] using split_pos p hp (b:=0) le_rfl x
  rw [show (fun x => pdf x*excess b x^(2*p))=(fun x => pdf x*(pos b x^(2*p)+pos b (-x)^(2*p))) from funext (fun x => congrArg (pdf x*·) (split_pos p hp hb x)),
    show (fun x => pdf x*x^(2*p))=(fun x => pdf x*(pos 0 x^(2*p)+pos 0 (-x)^(2*p))) from funext (fun x => congrArg (pdf x*·) (orig x))]
  rw [symmetry p hb,symmetry p le_rfl]
  change 2*(∫ x, f x)≤Real.exp (-b^2/2)*(2*∫ x, g x)
  linarith

theorem standard_excess_fourth {b : ℝ} (hb : 0≤b) :
    (∫ x, excess b x^4 ∂gaussianReal 0 1) ≤ 3*Real.exp (-b^2/2) := by
  simpa [standard_fourth,mul_comm] using standard_excess_moment 2 (by decide) hb

theorem standard_excess_second {b : ℝ} (hb : 0≤b) :
    (∫ x, excess b x^2 ∂gaussianReal 0 1) ≤ Real.exp (-b^2/2) := by
  simpa [standard_second] using standard_excess_moment 1 (by decide) hb
end Paper.GaussianClip

