import Paper.ExactLiftsGeometry
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-! Lemma 7.2 in its original normalized-operator formulation. -/
noncomputable section
namespace Paper.ExactLifts
open Set Matrix ScalarPrice
open scoped Pointwise
variable {r s : ℕ}

/-- The manuscript's S_D, with the Euclidean operator and vector norms. -/
def schurBody (D : Mat s r) : Set (Vec s) :=
  {z | ∃ Y : Mat s r, ∃ c : Space r, ‖Y.toEuclideanLin.toContinuousLinearMap‖≤1 ∧
    ‖c‖≤1 ∧ (D.hadamard Y) *ᵥ c.ofLp = z}

theorem schurBody_eq_factors (D : Mat s r) : schurBody D = factors D 1 1 := by
  ext z
  constructor
  · rintro ⟨Y,c,hY,hc,he⟩
    refine ⟨Y,c.ofLp,(contraction_iff_opNorm _ zero_le_one).mpr hY,?_,fun j => ?_⟩
    · simpa [EuclideanSpace.real_norm_sq_eq] using pow_le_pow_left₀ (norm_nonneg c) hc 2
    · exact congrFun he j
  · rintro ⟨Y,c,hY,hc,he⟩
    let x : Space r := WithLp.toLp 2 c
    refine ⟨Y,x,(contraction_iff_opNorm _ zero_le_one).mp hY,?_,funext he⟩
    apply le_of_sq_le_sq _ zero_le_one
    simpa [x,EuclideanSpace.real_norm_sq_eq] using hc

/-- Both matrix lifts, compact convex geometry, central symmetry, and
coordinatewise solidity of the specified dilate. -/
theorem exact_lifts (D : Mat s r) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0<M) :
    let K := (ρ*M) • schurBody D
    IsCompact K ∧ Convex ℝ K ∧ (∀ z ∈ K, -z ∈ K) ∧
      (∀ z ∈ K, ∀ y : Vec s, (∀ j, |y j|≤|z j|) → y∈K) ∧
      (∀ z, z∈K ↔ linearLift D ρ M z) ∧ (∀ z, z∈K ↔ squareLift D ρ M z) := by
  dsimp only
  rw [schurBody_eq_factors,dilate_eq_factors _ hρ hM]
  exact ⟨factors_compact _ hρ.le hM.le,factors_convex _ _ _,
    fun _ hz => factors_solid _ _ _ hz (by simp),fun _ hz _ hy => factors_solid _ _ _ hz hy,
    fun z => (factors_iff_rowLift _ _ _ z).trans (rowLift_iff_linearLift _ hρ _ z),
    fun z => (factors_iff_rowLift _ _ _ z).trans (rowLift_iff_squareLift _ _ _ z)⟩

/-- Convexity of the set of coordinate squares follows from the square lift
even though the square map itself is nonlinear. -/
theorem convex_coordinate_squares (D : Mat s r) (ρ M : ℝ) :
    Convex ℝ ((fun z : Vec s => fun j => (z j)^2) '' factors D ρ M) := by
  rintro _ ⟨z,hz,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  let v := fun j => Real.sqrt (a*(z j)^2+b*(y j)^2)
  have vs (j) : (v j)^2=a*(z j)^2+b*(y j)^2 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)))
  refine ⟨v,?_,funext vs⟩
  have iff (z : Vec s) := (factors_iff_rowLift D ρ M z).trans (rowLift_iff_squareLift D ρ M z)
  obtain ⟨u,hu,hu',Q,hQ,hq,he⟩ := (iff z).mp hz
  obtain ⟨k,hk,hk',R,hR,hr,hf⟩ := (iff y).mp hy
  apply (iff v).mpr
  let U := fun j => a • Q j + b • R j
  have hU (j) : (U j).PosSemidef := ((hQ j).smul ha).add ((hR j).smul hb)
  have qu (j) (x) : quad (U j) x=a*quad (Q j) x+b*quad (R j) x := by
    simp [U,quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  refine ⟨fun i => a*u i+b*k i,fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hk i)),?_,
    U,hU,(budget_equiv ρ hU).mpr (fun x => ?_),fun j => ?_⟩
  · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hu' ha,mul_le_mul_of_nonneg_left hk' hb]
  · simp only [qu,Finset.sum_add_distrib,←Finset.mul_sum]
    calc
      _ ≤ a*(ρ^2*∑ i, u i*(x i)^2)+b*(ρ^2*∑ i, k i*(x i)^2) :=
        add_le_add (mul_le_mul_of_nonneg_left ((budget_equiv ρ hQ).mp hq x) ha)
          (mul_le_mul_of_nonneg_left ((budget_equiv ρ hR).mp hr x) hb)
      _ = _ := by
        simp only [Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
  · rw [vs,qu]
    exact add_le_add (mul_le_mul_of_nonneg_left (he j) ha) (mul_le_mul_of_nonneg_left (hf j) hb)

end Paper.ExactLifts
