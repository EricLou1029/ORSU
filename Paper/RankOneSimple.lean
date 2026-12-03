import Paper.PlanarSharp
import Paper.RankOnePrice
import Paper.RankOneCone

/-! The sharp scalar minimax price for a simple, separated nominal top. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace ENNReal
variable {n : ℕ} {A : Endom (n+1)}
variable {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ} {δ g M : ℝ}

/-- A simple nominal top and an attained positive gap greater than twice
the perturbation radius give scalar price exactly two, in arbitrary dimension. -/
theorem simpleTop_price (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, i ≠ 0 → g ≤ a 0-a i)
    {j : Fin (n+1)} (hj : j≠0) (hgj : a 0-a j=g) (hM : 0<M) :
    allPrice (covarianceClass A 0 δ M) = 2 := by
  obtain ⟨c,d,hd,hdc,hcs,hcd⟩ := rankOne_cap_constants hδ hg
  have hp := exact_scalar_linearization_price (covarianceClass_compact (A:=A) (k:=0) (M:=M) (δ:=δ))
    ⟨0,zero_mem_covarianceClass hA hδ.le hM.le⟩ (fun _ => covarianceClass_neg) covarianceClass_star
  rw [hp.1,hp.2.1]
  have gap (i) : a i=a 0 ∨ g≤a 0-a i := by
    by_cases hi : i=0
    · simp [hi]
    · exact Or.inr (hgap i hi)
  refine (rankOne_dilation_le_two hA hf hδ hg gap hM).antisymm ?_
  apply two_le_dilationPrice_of_cone hM (hf.1.norm_eq_one 0) (hf.1.norm_eq_one j)
    ((orthonormal_iff_ite.mp hf.1 0 j).trans (if_neg hj.symm)) hd hdc hcs
    (fun x hx => hx.1) (fun _ hx => rankOne_cone_bound hA hf hδ hg hgap hd hdc hcs hcd hj hx)
    (fun _ => covarianceClass_neg)
  · exact rankOne_cap_endpoint hA hf hδ hg hgap hd hdc hcs hcd hj hgj hM rfl
  · exact rankOne_cap_endpoint hA hf hδ hg hgap hd hdc hcs hcd hj hgj hM (by ring)

end Paper
