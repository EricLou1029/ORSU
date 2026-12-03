import Mathlib.RingTheory.Binomial
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact Toeplitz square root of the lower triangular mask. -/
noncomputable section
namespace Paper.Sylvester
open Finset

def toeplitzCoeff (t : ℕ) : ℝ := (Nat.centralBinom t : ℝ) / 4^t

def beta (d : ℕ) : ℝ := ∑ t ∈ range d, toeplitzCoeff t ^ 2

theorem beta_nonneg (d : ℕ) : 0 ≤ beta d := sum_nonneg (fun _ _ => sq_nonneg _)

theorem beta_mono : Monotone beta := by
  intro d e he
  exact sum_le_sum_of_subset_of_nonneg (range_mono he) (fun _ _ _ => sq_nonneg _)

theorem coeff_succ (n : ℕ) :
    (2*((n:ℝ)+1))*toeplitzCoeff (n+1) = (2*n+1)*toeplitzCoeff n := by
  have h : ((n:ℝ)+1)*(Nat.centralBinom (n+1) : ℝ) = 2*(2*n+1)*Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold toeplitzCoeff
  rw [pow_succ]
  field_simp
  nlinarith

private theorem choose_step (a : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * Ring.choose a (n+1) = Ring.choose a n * (a-n) := by
  simpa [nsmul_eq_mul] using (Ring.choose_smul_choose a (Nat.le_succ n))

private theorem choose_half (n : ℕ) :
    Ring.choose (-(1/2):ℝ) n = (-1 : ℝ)^n * toeplitzCoeff n := by
  induction n with
  | zero => simp [toeplitzCoeff]
  | succ n ih =>
    have h := choose_step (-(1/2):ℝ) n
    rw [ih] at h
    rw [pow_succ]
    apply (mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0))
    rw [h]
    have hh := congrArg (fun r : ℝ => (-1:ℝ)^n*r) (coeff_succ n)
    linarith only [hh]

private theorem choose_minus_one (n : ℕ) : Ring.choose (-1:ℝ) n = (-1:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := choose_step (-1) n
    rw [ih] at h
    apply (mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0))
    rw [h,pow_succ]
    ring

/-- Exact convolution needed for the factorization of the triangular mask. -/
theorem toeplitz_convolution (n : ℕ) :
    (∑ i ∈ range (n+1), toeplitzCoeff i * toeplitzCoeff (n-i)) = 1 := by
  have hv := Ring.add_choose_eq n (Commute.all (-(1/2) : ℝ) (-(1/2)))
  rw [show (-(1/2):ℝ) + -(1/2) = -1 by norm_num,choose_minus_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Ring.choose (-(1/2):ℝ) i * Ring.choose (-(1/2):ℝ) j)] at hv
  apply (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℝ) ≠ 0)))
  rw [mul_one,Finset.mul_sum]
  nth_rw 2 [hv]
  apply sum_congr rfl
  intro i hi
  rw [choose_half,choose_half]
  have hi' : i+(n-i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  calc (-1:ℝ)^n*(toeplitzCoeff i*toeplitzCoeff (n-i)) =
      ((-1:ℝ)^i*(-1:ℝ)^(n-i))*(toeplitzCoeff i*toeplitzCoeff (n-i)) := by rw [← pow_add,hi']
       _ = _ := by ring


def prefixLeft (r t : ℕ) := if t < r then toeplitzCoeff (r-1-t) else 0
def prefixRight (j t : ℕ) := if j ≤ t then toeplitzCoeff (t-j) else 0

theorem prefix_factor {r d : ℕ} (hr : r ≤ d) (j : ℕ) :
    ∑ t ∈ range d, prefixLeft r t * prefixRight j t = if j < r then 1 else 0 := by
  classical
  have reduce : ∑ t ∈ range d, prefixLeft r t * prefixRight j t =
      ∑ t ∈ Ico j r, prefixLeft r t * prefixRight j t := by
    apply (sum_subset _ _).symm
    · intro t ht
      exact mem_range.mpr ((mem_Ico.mp ht).2.trans_le hr)
    · intro t _ htt
      simp only [mem_Ico,not_and] at htt
      by_cases h : j ≤ t
      · simp [prefixLeft,htt h]
      · simp [prefixRight,h]
  rw [reduce]
  by_cases hj : j < r
  · rw [if_pos hj,sum_Ico_eq_sum_range]
    have he : r-j = (r-1-j)+1 := by omega
    rw [he,← toeplitz_convolution (r-1-j)]
    apply sum_congr rfl
    intro t ht
    have ht' := mem_range.mp ht
    have htr : j+t < r := by omega
    simp [prefixLeft,prefixRight,htr,
      show r-1-(j+t) = r-1-j-t by omega,mul_comm]
  · simp [hj,Ico_eq_empty_of_le (Nat.le_of_not_gt hj)]

theorem prefixLeft_sq {r d : ℕ} (hr : r ≤ d) :
    ∑ t ∈ range d, prefixLeft r t ^ 2 ≤ beta d := by
  have eq : ∑ t ∈ range d, prefixLeft r t ^ 2 = ∑ t ∈ range r, prefixLeft r t ^ 2 := by
    apply (sum_subset (range_mono hr) _).symm
    intro t _ ht
    simp [prefixLeft,mem_range.mpr.mt ht]
  rw [eq]
  calc ∑ t ∈ range r, prefixLeft r t ^ 2 =
      ∑ t ∈ range r, toeplitzCoeff (r-1-t)^2 := sum_congr rfl (fun t ht => by
        simp [prefixLeft,mem_range.mp ht])
       _ = beta r := sum_range_reflect (fun t => toeplitzCoeff t ^ 2) r
       _ ≤ _ := beta_mono hr

theorem prefixRight_sq (j d : ℕ) :
    ∑ t ∈ range d, prefixRight j t ^ 2 ≤ beta d := by
  have eq : ∑ t ∈ range d, prefixRight j t ^ 2 = ∑ t ∈ Ico j d, prefixRight j t ^ 2 := by
    apply (sum_subset (fun t ht => mem_range.mpr (mem_Ico.mp ht).2) _).symm
    intro t ht hh
    have hnt : ¬ j ≤ t := fun h => hh (mem_Ico.mpr ⟨h,mem_range.mp ht⟩)
    simp [prefixRight,hnt]
  rw [eq,sum_Ico_eq_sum_range]
  simpa [prefixRight,beta,Nat.add_sub_cancel_left] using (beta_mono (Nat.sub_le d j))


end Paper.Sylvester

