import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
namespace FreshAxis
noncomputable section
def f (g d t : ℝ) := (d^2 - t^2) / (g*(g-2*t))
def fp (g d t : ℝ) := ((-2*t)*(g-2*t)+2*(d^2-t^2))/(g*(g-2*t)^2)
theorem first {g d t : ℝ} (hg : g ≠ 0) (ht : g-2*t ≠ 0) :
    HasDerivAt (f g d) (fp g d t) t := by
  have a := HasDerivAt.sub (hasDerivAt_const t (d^2)) ((hasDerivAt_id t).pow 2)
  have b := (HasDerivAt.sub (hasDerivAt_const t g) ((hasDerivAt_id t).const_mul 2)).const_mul g
  convert a.div b (mul_ne_zero hg ht) using 1 <;> try rfl
  all_goals try dsimp [f,fp]
  all_goals field_simp [hg,ht] <;> ring
theorem second {g d t : ℝ} (hg : g≠0) (ht : g-2*t≠0) :
    HasDerivAt (deriv (f g d)) (-2*(g^2-4*d^2)/(g*(g-2*t)^3)) t := by
  have hloc : deriv (f g d) =ᶠ[nhds t] fp g d := by
    have hn : ∀ᶠ u in nhds t, g-2*u ≠ 0 := (show Continuous (fun u : ℝ => g-2*u) by fun_prop).continuousAt.eventually_ne ht
    filter_upwards [hn] with u hu using (first hg hu).deriv
  have c := HasDerivAt.sub (hasDerivAt_const t g) ((hasDerivAt_id t).const_mul 2)
  have v := HasDerivAt.add (((hasDerivAt_id t).const_mul (-2)).mul c)
    ((HasDerivAt.sub (hasDerivAt_const t (d^2)) ((hasDerivAt_id t).pow 2)).const_mul 2)
  have w := (c.pow 2).const_mul g
  apply HasDerivAt.congr_of_eventuallyEq _ hloc
  convert v.div w (mul_ne_zero hg (pow_ne_zero 2 ht)) using 1 <;> try rfl
  all_goals try dsimp [fp]
  all_goals field_simp [hg,ht] <;> ring
end
end FreshAxis
#print axioms FreshAxis.second




theorem FreshAxis.original_formula {g d t : ℝ} (dpos : 0 < d) (gap : 2*d < g)
    (tmem : t ∈ Set.Icc 0 d) :
    deriv (deriv (FreshAxis.f g d)) t = -2*(g^2-4*d^2)/(g*(g-2*t)^3) ∧
    deriv (deriv (FreshAxis.f g d)) t < 0 := by
  have gp : 0 < g := by linarith
  have den : 0 < g-2*t := by linarith [tmem.2]
  have num : 0 < g^2-4*d^2 := by nlinarith [mul_pos (sub_pos.mpr gap) (show 0 < g+2*d by linarith)]
  have e := (FreshAxis.second (d := d) gp.ne' den.ne').deriv
  refine ⟨e,?_⟩
  rw [e]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) num) (mul_pos gp (pow_pos den _))
#print axioms FreshAxis.original_formula
