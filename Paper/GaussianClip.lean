import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Scalar Gaussian fourth moments and clipping remainders used in §8. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

def pdf := gaussianPDFReal 0 1

theorem pdf_eq (x : ℝ) : pdf x=(Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2)*x^2) := by
  simp only [pdf,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]; rw [show -(1/2:ℝ)*x^2= -x^2/2 by ring]

theorem integrable_pdf_pow (p : ℕ) : Integrable (fun x : ℝ => pdf x*x^p) := by
  let hp := integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (s:=(p:ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) p])
  have h := hp.const_mul ((Real.sqrt (2*Real.pi))⁻¹)
  simpa only [pdf_eq,Real.rpow_natCast,mul_left_comm,mul_assoc,mul_comm] using h

private theorem std_even (p : ℕ) : (∫ x, x^(2*p) ∂gaussianReal 0 1) =
    (2*(Real.sqrt (2*Real.pi))⁻¹) *
      ((1/2:ℝ)^(-((2*p:ℕ)+1:ℝ)/2)*(1/2)*Real.Gamma (((2*p:ℕ)+1:ℝ)/2)) := by
  let f := fun x : ℝ => pdf x*x^(2*p)
  have even (x) : f (-x)=f x := by simp [f,pdf_eq,pow_mul]
  have en : ∫ x in Iic (0:ℝ), f x = ∫ x in Ioi (0:ℝ), f x := by
    calc _ = ∫ x in Ioi (0:ℝ), f (-x) := by simp
         _ = _ := by simp_rw [even]
  have eq : (∫ x : ℝ, f x) = 2*∫ x in Ioi (0:ℝ), f x := by
    have hf : Integrable f := integrable_pdf_pow _
    rw [←integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hf,compl_Ioi,en]; ring
  have half := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=((2*p:ℕ):ℝ)) (b:=1/2)
    (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _)) (by norm_num)
  simp only [Real.rpow_natCast,Real.rpow_two] at half
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
  change (∫ x, f x)=_
  rw [eq]
  have ef : f=fun x => (Real.sqrt (2*Real.pi))⁻¹ * (x^(2*p)*Real.exp (-(1/2)*x^2)) := by
    funext x; dsimp only [f]; rw [pdf_eq]; ring
  rw [ef,integral_const_mul,half]; ring

theorem standard_fourth : (∫ x : ℝ, x^4 ∂gaussianReal 0 1)=3 := by
  have hi := std_even 2
  have h0 := std_even 0
  norm_num only [Nat.reduceMul,Nat.cast_ofNat,Nat.cast_zero,zero_add,pow_zero,integral_const,
    probReal_univ,smul_eq_mul,one_mul] at hi h0
  rw [show -(5/2:ℝ)=-(1/2)+(-2:ℤ) by norm_num,Real.rpow_add (by norm_num),
    Real.rpow_intCast,show (5/2:ℝ)=(1/2+1)+1 by norm_num,Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num)] at hi
  norm_num at hi h0
  linarith

theorem standard_second : (∫ x : ℝ, x^2 ∂gaussianReal 0 1)=1 := by
  have hi := std_even 1
  have h0 := std_even 0
  norm_num only [Nat.reduceMul,Nat.cast_ofNat,Nat.cast_zero,zero_add,pow_zero,integral_const,
    probReal_univ,smul_eq_mul,one_mul] at hi h0
  rw [show -(3/2:ℝ)=-(1/2)+(-1:ℤ) by norm_num,Real.rpow_add (by norm_num),
    Real.rpow_intCast,show (3/2:ℝ)=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num)] at hi
  norm_num at hi h0
  linarith

end Paper.GaussianClip



