import Paper.FlatTriangle
import Paper.NestedRadius

/-! Every coordinate restriction of the triangular body is a smaller triangular body. -/
noncomputable section
namespace Paper.Lorentz
open Finset ExactLifts Threshold TriangularLower ScalarPrice Sylvester
variable {n : ℕ}

theorem beta_le_h (k : ℕ) : beta k ≤ harmonicSum k := by
  induction k with
  | zero => simp [beta,harmonicSum]
  | succ i ih =>
    rw [beta,sum_range_succ,←beta,harmonicSum,sum_range_succ,←harmonicSum]
    apply add_le_add ih
    rcases i with _ | i
    · norm_num [toeplitzCoeff]
    · have h := coeff_sq_le (Nat.succ_pos i)
      apply h.trans
      apply one_div_le_one_div_of_le (by positivity)
      have hp : 2≤Real.pi := by linarith [Real.pi_gt_three]
      have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ (i : ℝ) + 1 by positivity)
      push_cast; linarith

theorem energy_subset {x : Vec n} (hx : x∈schurBody (mask n)) (A : Finset (Fin n)) :
    ∑ j ∈ A, x j^2 ≤ harmonicSum A.card ^2 := by
  let R := A.orderEmbOfFin rfl
  let z : Space A.card := WithLp.toLp 2 (fun t => x (R t))
  have hz := triangle_restrict R hx
  let code : ChainCodes (mask A.card) A.card :=
    ⟨id,Fin.val,Function.surjective_id,fun t => ⟨t,rfl⟩,fun _ _ => rfl⟩
  have norm := (factor_radius_bound _ z hz).trans ((nested_upper code).trans (beta_le_h _))
  have pow := pow_le_pow_left₀ (norm_nonneg _) norm 2
  rw [EuclideanSpace.real_norm_sq_eq] at pow
  have eq : ∑ j ∈ A, x j^2 = ∑ t : Fin A.card, x (R t)^2 := by
    rw [←Finset.sum_attach A (fun j => (x j)^2)]
    exact ((A.orderIsoOfFin rfl).toEquiv.sum_comp (fun j : A => x j.val^2)).symm
  rw [eq]; exact pow

def flatHeight (k : ℕ) := harmonicSum k/(Real.pi*Real.sqrt (2*k))

theorem flat_subset (A : Finset (Fin n)) (hA : 0<A.card) :
    (fun j => if j∈A then flatHeight A.card else 0)∈schurBody (mask n) := by
  classical
  let R := A.orderEmbOfFin rfl
  have h := triangle_extend R (triangle_flat hA)
  convert h using 1
  funext j
  by_cases hj : j∈A
  · have hr : j∈Set.range R := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨t,rfl⟩ := hr
    rw [if_pos hj]; exact (pad_in R.toEmbedding (fun _ => flatHeight A.card) t).symm
  · have hr : j∉Set.range R := by rwa [Finset.range_orderEmbOfFin]
    rw [if_neg hj,pad_out _ _ hr]

end Paper.Lorentz
