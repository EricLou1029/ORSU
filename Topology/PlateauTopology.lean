import Paper.PlateauTopology
import HamSandwich.SphereOddDegree.BorsukUlam

/-! The closed form of Proposition 3.4 with the checked Borsuk–Ulam dependency. -/
noncomputable section
namespace Paper.PlateauTopology
open ScalarPrice Set
theorem proposition_3_4 {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
    (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n) {δ M : ℝ}
    (hd : 0≤δ) (hm : 0<M) :
    let K := covarianceClass A k δ M
    IsLeast {m : ℕ | ∃ φ : C(K,Space m), error φ<M} (Module.finrank ℝ (plateau v a k δ)) := by
  apply observation_count _ hA hf k hd hm
  intro d f
  cases d with
  | zero =>
    let x : Space 1 := EuclideanSpace.single 0 (1:ℝ)
    exact ⟨⟨x,by simp [x]⟩,Subsingleton.elim _ _⟩
  | succ l => exact SphereOddDegree.borsuk_ulam f
end Paper.PlateauTopology
