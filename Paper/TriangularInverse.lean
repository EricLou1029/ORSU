import Paper.TriangularModes
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The bidiagonal inverse, its tridiagonal Gram matrix, and the sine boundary conditions. -/
noncomputable section
namespace Paper.TriangularModes
open Matrix ExactLifts TriangularLower Finset
variable {n : ℕ}

def difference (n : ℕ) : Mat n n := Matrix.of fun i j =>
  (if i=j then (1:ℝ) else 0)-(if i.val=j.val+1 then 1 else 0)

theorem difference_row (x : Fin n → ℝ) (i : Fin n) :
    (difference n *ᵥ x) i=x i-(if h : 0 < (i:ℕ) then x ⟨i.val-1,by omega⟩ else 0) := by
  simp only [mulVec,dotProduct,difference,of_apply,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  congr 1
  split_ifs with h
  · let p : Fin n := ⟨i.val-1,by omega⟩
    have iff (j : Fin n) : i.val=j.val+1 ↔ p=j := by dsimp [p]; rw [Fin.ext_iff]; dsimp; omega
    simp_rw [iff]; simp [p]
  · apply sum_eq_zero; intro j _
    rw [if_neg (by omega : i.val ≠ j.val+1)]

theorem difference_column (x : Fin n → ℝ) (i : Fin n) :
    ((difference n)ᵀ *ᵥ x) i=x i-(if h : i.val+1<n then x ⟨i.val+1,h⟩ else 0) := by
  simp only [mulVec,dotProduct,transpose_apply,difference,of_apply,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  congr 1
  split_ifs with h
  · let p : Fin n := ⟨i.val+1,h⟩
    have iff (j : Fin n) : j.val=i.val+1 ↔ j=p := by rw [Fin.ext_iff]
    simp_rw [iff]; simp [p]
  · apply sum_eq_zero; intro j _
    rw [if_neg (by omega : j.val ≠ i.val+1)]

theorem inverse_triangle : (mask n)⁻¹=difference n := by
  apply Matrix.inv_eq_left_inv
  ext i j
  change (difference n*ᵥ(fun a => mask n a j)) i=_
  rw [difference_row,Matrix.one_apply]
  change (if j.val ≤ i.val then (1:ℝ) else 0) -
    (if 0 < (i:ℕ) then (if j.val ≤ i.val-1 then 1 else 0) else 0) = if i=j then 1 else 0
  simp only [Fin.ext_iff]
  split_ifs <;> norm_num <;> omega

theorem inverse_gram_entry (i j : Fin n) :
    (((difference n)ᵀ)*difference n) i j =
      if i=j then (if i.val+1<n then 2 else 1) else
      if i.val+1=j.val ∨ j.val+1=i.val then -1 else 0 := by
  change ((difference n)ᵀ *ᵥ(fun a => difference n a j)) i=_
  rw [difference_column]
  simp only [difference,of_apply,Fin.ext_iff]
  split_ifs <;> simp_all <;> first | omega | norm_num

theorem sine_boundary (j : Fin n) : sine j 0=0 ∧ sine j (n+1)=sine j n := by
  refine ⟨by simp [sine],?_⟩
  have e := sine_step j n
  rw [end_cosine,mul_zero] at e
  exact sub_eq_zero.mp e

end Paper.TriangularModes
