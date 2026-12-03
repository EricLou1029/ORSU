import PlateauTopology

set_option autoImplicit false
noncomputable section
open Paper ScalarPrice Set Paper.PlateauTopology
open scoped RealInnerProductSpace

namespace FreshEarly
theorem least_count {n : ℕ} (k : Fin n) (A : Endom n) (hA : A.IsPositive)
    (v : Fin n → Space n) (a : Fin n → ℝ) (hf : OrderedFrame A v a)
    {δ M : ℝ} (hd : 0≤δ) (hM : 0<M) :
    let K := covarianceClass A k δ M
    let F := plateau v a k δ
    IsLeast {m : ℕ | ∃ f : C(K,Space m),
      sInf {b : ℝ | 0≤b ∧ ∃ d : Space m → Space n, Measurable d ∧
        ∀ x : K, ‖d (f x)-x.val‖ ≤ b}<M} (Module.finrank ℝ F) :=
  proposition_3_4 hA hf k hd hM
#print axioms least_count
end FreshEarly
