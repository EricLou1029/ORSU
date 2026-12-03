import Paper.Model
import Mathlib.Analysis.Matrix.Order

/-! The coordinate-square semidefinite lift in Lemma 7.2. -/
noncomputable section
namespace Paper.ExactLifts
open Matrix Set
open scoped MatrixOrder
variable {r s : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def quad (Q : Mat r r) (x : Vec r) : ℝ := x ⬝ᵥ Q *ᵥ x

/-- The quadratic form of WᵀW is bounded by the diagonal budget. -/
def rowBudget (W : Mat s r) (ρ : ℝ) (u : Vec r) : Prop :=
  ∀ x : Vec r, ∑ j, ((W *ᵥ x) j)^2 ≤ ρ^2*∑ i, u i*(x i)^2

/-- A matrix of rows matching the required coordinates, with bounded
column-square budget. -/
def rowLift (D : Mat s r) (ρ M : ℝ) (z : Vec s) : Prop :=
  ∃ u : Vec r, (∀ i, 0≤u i) ∧ ∑ i, u i≤M^2 ∧ ∃ W : Mat s r,
    rowBudget W ρ u ∧ ∀ j, D j ⬝ᵥ W j = z j

/-- The square lift of Lemma 7.2, with one positive semidefinite certificate per row. -/
def squareLift (D : Mat s r) (ρ M : ℝ) (z : Vec s) : Prop :=
  ∃ u : Vec r, (∀ i, 0≤u i) ∧ ∑ i, u i≤M^2 ∧ ∃ Q : Fin s → Mat r r,
    (∀ j, (Q j).PosSemidef) ∧ ((ρ^2) • diagonal u - ∑ j, Q j).PosSemidef ∧
    ∀ j, (z j)^2 ≤ quad (Q j) (D j)

theorem gram_form (B : Mat s r) (x y : Vec r) :
    x ⬝ᵥ (Bᴴ*B) *ᵥ y = (B*ᵥx) ⬝ᵥ (B*ᵥy) := by
  rw [←mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose]
  simp

private theorem psd_cauchy {Q : Mat r r} (hQ : Q.PosSemidef) (x y : Vec r) :
    (x ⬝ᵥ Q *ᵥ y)^2 ≤ quad Q x * quad Q y := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  change Q=Bᴴ*B at hB
  rw [hB,quad,quad,gram_form,gram_form,gram_form]
  simpa [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B*ᵥx) (B*ᵥy)

private theorem rankOne_quad (v x : Vec r) : quad (vecMulVec v v) x = (v ⬝ᵥ x)^2 := by
  simp [quad,vecMulVec_mulVec,dotProduct_smul,smul_eq_mul, dotProduct_comm x v,pow_two]

theorem budget_equiv {Q : Fin s → Mat r r} {u : Vec r} (ρ : ℝ)
    (hQ : ∀ j, (Q j).PosSemidef) :
    ((ρ^2) • diagonal u - ∑ j, Q j).PosSemidef ↔
      ∀ x : Vec r, ∑ j, quad (Q j) x ≤ ρ^2*∑ i, u i*(x i)^2 := by
  have hs := posSemidef_sum Finset.univ (fun j _ => hQ j)
  have hd (x : Vec r) : x ⬝ᵥ diagonal u *ᵥ x = ∑ i, u i*(x i)^2 := by
    simp [dotProduct,Matrix.mulVec_diagonal,pow_two,mul_left_comm]
  rw [posSemidef_iff_dotProduct_mulVec,and_iff_right
    (((isHermitian_diagonal u).smul (IsSelfAdjoint.all (ρ^2))).sub hs.1)]
  simp [quad,sub_mulVec,smul_mulVec,sum_mulVec,dotProduct_sub,dotProduct_smul,
    dotProduct_sum,smul_eq_mul,hd]

/-- A single PSD row certificate admits an actual row attaining z,
including when the quadratic form of d vanishes. -/
theorem extract_row {Q : Mat r r} (hQ : Q.PosSemidef) (d : Vec r) {z : ℝ}
    (hz : z^2≤quad Q d) :
    ∃ w : Vec r, d ⬝ᵥ w=z ∧ ∀ x : Vec r, (w ⬝ᵥ x)^2 ≤ quad Q x := by
  let e := quad Q d
  have q0 (x : Vec r) : 0 ≤ quad Q x := by simpa [quad] using hQ.dotProduct_mulVec_nonneg x
  by_cases he : e=0
  · have hze : z=0 := by change z^2≤e at hz; nlinarith
    exact ⟨0,by simp [hze],fun x => by simpa using q0 x⟩
  have ep : 0 < e := lt_of_le_of_ne (q0 d) (Ne.symm he)
  refine ⟨(z/e) • (Q *ᵥ d),?_,?_⟩
  · rw [dotProduct_smul,smul_eq_mul]; change (z/e)*e=z; exact div_mul_cancel₀ _ he
  · intro x
    rw [dotProduct_comm, dotProduct_smul,smul_eq_mul,mul_pow,div_pow]
    have cs := psd_cauchy hQ x d
    change _ ≤ quad Q x*e at cs
    have hz' : z^2≤e := hz
    calc _ ≤ (z^2/e^2)*(quad Q x*e) := mul_le_mul_of_nonneg_left cs (by positivity)
         _ ≤ quad Q x := by
           rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos ep)]
           nlinarith [mul_nonneg (sub_nonneg.mpr hz') (mul_nonneg (q0 x) ep.le)]

/-- Equivalence of the row and the coordinate-square certificates without
assuming nonzero row budgets or nonzero coordinate factors. -/
theorem rowLift_iff_squareLift (D : Mat s r) (ρ M : ℝ) (z : Vec s) :
    rowLift D ρ M z ↔ squareLift D ρ M z := by
  constructor
  · rintro ⟨u,hpos,hs,W,hw,he⟩
    let Q := fun j => vecMulVec (W j) (W j)
    have hQ (j) : (Q j).PosSemidef := by simpa [Q] using posSemidef_vecMulVec_self_star (W j)
    refine ⟨u,hpos,hs,Q,hQ,(budget_equiv ρ hQ).mpr (fun x => ?_),fun j => ?_⟩
    · simpa [Q,rankOne_quad,Matrix.mulVec] using hw x
    · rw [show quad (Q j) (D j) = (W j ⬝ᵥ D j)^2 from rankOne_quad _ _,
        dotProduct_comm (W j) (D j),he]
  · rintro ⟨u,hpos,hs,Q,hQ,hb,hz⟩
    choose W hW hquad using fun j => extract_row (hQ j) (D j) (hz j)
    refine ⟨u,hpos,hs,W,fun x => ?_,hW⟩
    exact (Finset.sum_le_sum fun j _ => hquad j x).trans ((budget_equiv ρ hQ).mp hb x)

end Paper.ExactLifts
