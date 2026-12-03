import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Squared canonical-distance estimate for Gaussian tensor processes in Chevet's inequality. -/

open scoped BigOperators

namespace Paper.KLChevet

/-- The tensor increment is split in its two factors.  Both radii measure squared
Euclidean coefficient norms and are independent of the numbers of rows and columns. -/
theorem tensor_increment_le {s t : ℕ} (a a' : Fin s → ℝ) (b b' : Fin t → ℝ)
    {R S : ℝ} (ha : ∑ i, (a' i) ^ 2 ≤ R ^ 2) (hb : ∑ k, (b k) ^ 2 ≤ S ^ 2) :
    (∑ i, ∑ k, (a i * b k - a' i * b' k) ^ 2) ≤
      2 * S ^ 2 * (∑ i, (a i - a' i) ^ 2) + 2 * R ^ 2 * (∑ k, (b k - b' k) ^ 2) := by
  calc
    _ ≤ ∑ i, ∑ k, (2 * (a i - a' i) ^ 2 * (b k) ^ 2 +
          2 * (a' i) ^ 2 * (b k - b' k) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      nlinarith only [sq_nonneg ((a i - a' i) * b k - a' i * (b k - b' k))]
    _ = 2 * (∑ i, (a i - a' i) ^ 2) * (∑ k, (b k) ^ 2) +
          2 * (∑ i, (a' i) ^ 2) * (∑ k, (b k - b' k) ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
      have h₁ : 0 ≤ ∑ i, (a i - a' i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h₂ : 0 ≤ ∑ k, (b k - b' k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr hb), mul_nonneg h₂ (sub_nonneg.mpr ha)]

end Paper.KLChevet
