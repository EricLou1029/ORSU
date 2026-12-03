import Paper.KLChevet.SudakovFernique
import Paper.KLChevetMetric

/-! Chevet's Gaussian comparison for finite families, with dimension-free constants. -/

open MeasureTheory Matrix FoML.ToMathlib
open scoped BigOperators

namespace Paper.KLChevet

variable {m s t : ℕ} [Nonempty (Fin m)]

/-- Gaussian width of a finite list of real vectors. The list can contain repetitions. -/
noncomputable def width (A : Matrix (Fin m) (Fin s) ℝ) : ℝ :=
  ∫ g, ⨆ j, (A.mulVec g) j ∂stdGaussianPi s

/-- Coefficients of the tensor-product process indexed by the paired rows of two lists. -/
def tensorRows (A : Matrix (Fin m) (Fin s) ℝ) (B : Matrix (Fin m) (Fin t) ℝ) :
    Matrix (Fin m) (Fin (s * t)) ℝ :=
  Matrix.of fun j l => A j (finProdFinEquiv.symm l).1 * B j (finProdFinEquiv.symm l).2

/-- Chevet's bound: each Gaussian width is multiplied by the Euclidean radius of
the other family, with no dependence of the constant on the ambient dimensions. -/
theorem width_tensorRows_le (A : Matrix (Fin m) (Fin s) ℝ) (B : Matrix (Fin m) (Fin t) ℝ)
    {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hA : ∀ j, ∑ i, A j i ^ 2 ≤ R ^ 2)
    (hB : ∀ j, ∑ k, B j k ^ 2 ≤ S ^ 2) :
    width (tensorRows A B) ≤ 2 * S * width A + 2 * R * width B := by
  let L := blockLeft A t
  let D := blockRight s B
  let C := (2 * S) • L + (2 * R) • D
  have inc (j k : Fin m) : ∑ l, (tensorRows A B j l - tensorRows A B k l) ^ 2 ≤
      ∑ l, (C j l - C k l) ^ 2 := by
    rw [← finProdFinEquiv.sum_comp (fun l => (tensorRows A B j l - tensorRows A B k l) ^ 2)]
    simp only [tensorRows, Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have cmp := tensor_increment_le (A j) (A k) (B j) (B k) (hA k) (hB j)
    refine cmp.trans ?_
    simp only [C, L, D, Fin.sum_univ_add, blockLeft, blockRight, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.append_left, Fin.append_right,
      Pi.zero_apply, mul_zero, zero_add, add_zero]
    simp_rw [← mul_sub, mul_pow, ← Finset.mul_sum]
    have ha : 0 ≤ ∑ i, (A j i - A k i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb : 0 ≤ ∑ i, (B j i - B k i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [mul_nonneg (sq_nonneg S) ha, mul_nonneg (sq_nonneg R) hb]
  have hL := (integrable_iSup_mulVec L).const_mul (2 * S)
  have hD := (integrable_iSup_mulVec D).const_mul (2 * R)
  calc
    width (tensorRows A B) ≤ width C := integral_iSup_mulVec_le C (tensorRows A B) inc
    _ ≤ ∫ g, (2 * S * (⨆ j, (L.mulVec g) j) + 2 * R * (⨆ j, (D.mulVec g) j))
          ∂stdGaussianPi (s + t) := by
      apply integral_mono (integrable_iSup_mulVec C) (hL.add hD)
      intro g
      apply ciSup_le
      intro j
      simp only [C, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (le_ciSup (Set.finite_range _).bddAbove j) (by positivity))
        (mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove j) (by positivity))
    _ = 2 * S * width A + 2 * R * width B := by
      rw [integral_add hL hD, integral_const_mul, integral_const_mul,
        integral_iSup_blockLeft, integral_iSup_blockRight, width, width]

end Paper.KLChevet
