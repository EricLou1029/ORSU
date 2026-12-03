import Paper.FixedExperiment
import Paper.Threshold
import Paper.DeepOuterFactors

/-! The full first-order displacement body is the reciprocal-gap Schur body. -/
noncomputable section
namespace Paper.FixedExperiment
open Set ScalarPrice ExactLifts JointOuter Threshold Matrix
open scoped Pointwise
variable {r s : ℕ}

theorem tail_factors (c : Geometry (Space r) (Space s)) (h : Vec r) (l : Vec s)
    (hH : c.H=coordDiag h) (hL : c.L=coordDiag l) (gap : ∀ i j,l j<h i) (z : Space s) :
    z∈tailSet c ↔ z.ofLp∈factors (fun j i => (h i-l j)⁻¹) 1 c.M := by
  constructor
  · rintro ⟨u,hu,X,hX,rfl⟩
    let W := entries X
    let Y := JointOuter.residual (gapMatrix h l) W
    have eq : action Y=LocalGraph.residual c.H c.L X := by
      dsimp [Y,LocalGraph.residual]; rw [residual_action,action_entries,hH,hL]
    refine ⟨Y,u.ofLp,(contraction_iff_opNorm _ zero_le_one).mpr (by change ‖action Y‖≤1; rwa [eq]),?_,?_⟩
    · rw [←EuclideanSpace.real_norm_sq_eq]; exact (sq_le_sq₀ (norm_nonneg _) c.amplitude_pos.le).mpr hu
    · intro j
      rw [←show action W=X from action_entries _]
      change _=∑ i,W j i*u i
      apply Finset.sum_congr rfl; intro i _
      change (h i-l j)⁻¹*((h i-l j)*W j i)*u i=_
      rw [inv_mul_cancel_left₀ (sub_pos.mpr (gap i j)).ne']
  · rintro ⟨Y,d,hY,hd,he⟩
    let D : Mat s r := fun j i => (h i-l j)⁻¹
    let W := D.hadamard Y
    let u : Space r := WithLp.toLp 2 d
    refine ⟨u,?_,action W,?_,?_⟩
    · apply (sq_le_sq₀ (norm_nonneg _) c.amplitude_pos.le).mp; rw [EuclideanSpace.real_norm_sq_eq]; exact hd
    · change ‖(action W).comp c.H-c.L.comp (action W)‖≤1
      rw [hH,hL,←residual_action]
      have eq : JointOuter.residual (gapMatrix h l) W=Y := by
        ext j i; change (h i-l j)*((h i-l j)⁻¹*Y j i)=_; rw [mul_inv_cancel_left₀ (sub_pos.mpr (gap i j)).ne']
      rw [eq]; exact (contraction_iff_opNorm _ zero_le_one).mp hY
    · ext j; exact he j

theorem tail_convex (c : Geometry (Space r) (Space s)) (h : Vec r) (l : Vec s)
    (hH : c.H=coordDiag h) (hL : c.L=coordDiag l) (gap : ∀ i j,l j<h i) : Convex ℝ (tailSet c) := by
  intro x hx y hy a b ha hb hab
  apply (tail_factors c h l hH hL gap _).mpr
  exact factors_convex _ _ _ ((tail_factors c h l hH hL gap _).mp hx)
    ((tail_factors c h l hH hL gap _).mp hy) ha hb hab

end Paper.FixedExperiment
