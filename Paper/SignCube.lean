import Paper.CodimensionTarget

/-! The type-two example motivating the finite-codimension lemma in §10. -/
noncomputable section
namespace Paper.Codimension
open Finset
variable {k : ℕ}

def signValue (x : Bool) : ℝ := if x then 1 else -1
def signCoordinate (i : Fin k) (x : Fin k → Bool) := signValue (x i)

private theorem norm_sign (x : Bool) : ‖signValue x‖=1 := by cases x <;> norm_num [signValue]

theorem sign_coordinate_norm (i : Fin k) : ‖signCoordinate i‖=1 := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (x:=signCoordinate i) zero_le_one).mpr (fun x=>(norm_sign (x i)).le)
  · simpa [signCoordinate,signValue] using norm_le_pi_norm (signCoordinate i) (fun _=>true)

theorem norm_signed_sum (a : Fin k → Bool) : ‖∑ i,signValue (a i) • signCoordinate i‖=(k:ℝ) := by
  apply le_antisymm
  · have sgn (v : Bool) : |signValue v|=1 := norm_sign v
    exact (norm_sum_le ..).trans_eq (by simp [norm_smul,sign_coordinate_norm,sgn])
  · have f (i : Fin k) : signValue (a i)*signCoordinate i a=1 := by cases h : a i <;> simp [signValue,signCoordinate,h]
    have h := norm_le_pi_norm (∑ i,signValue (a i) • signCoordinate i) a
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f] using h
end Paper.Codimension
