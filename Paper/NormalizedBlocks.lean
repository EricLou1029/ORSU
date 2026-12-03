import Paper.NormalizedSlater

/-! The exact primal square constraints and their return to raw physical coordinates. -/
noncomputable section
namespace Paper.Moment
open Set Matrix ScalarPrice ExactLifts SpectralRecovery Target
open scoped Pointwise
variable {n r s : ℕ}

def momentBlocks (D : Mat s r) (ρ M : ℝ) (z : Vec s) (u : Vec r) (Q : Fin s → Mat r r) : Prop :=
  (∀ i,0≤u i) ∧ ∑ i,u i≤M^2 ∧ (∀ j,(Q j).PosSemidef) ∧
    ((ρ^2) • diagonal u-∑ j,Q j).PosSemidef ∧ ∀ j,z j≤quad (Q j) (D j)

theorem normalized_lift_iff (D : Mat s r) {z : Vec s} (hz : ∀ i,0≤z i) :
    z∈coordinateSquares (schurPrior D) ↔ ∃ u Q,momentBlocks D 1 1 z u Q := by
  have iff (x : Space s) : x∈schurPrior D ↔ squareLift D 1 1 x.ofLp := by
    change x.ofLp∈schurBody D ↔ _
    rw [schurBody_eq_factors,factors_iff_rowLift,rowLift_iff_squareLift]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,sum,Q,pd,bd,coord⟩ := (iff x).mp hx
    exact ⟨u,Q,hu,sum,pd,bd,coord⟩
  · rintro ⟨u,Q,hu,sum,pd,bd,coord⟩
    let x : Space s := WithLp.toLp 2 (fun i=>Real.sqrt (z i))
    refine ⟨x,(iff x).mpr ⟨u,hu,sum,Q,pd,bd,?_⟩,funext (fun i=>Real.sq_sqrt (hz i))⟩
    intro j; change (Real.sqrt (z j))^2≤_; rw [Real.sq_sqrt (hz j)]; exact coord j

private theorem quad_scale (Q : Mat r r) (x : Vec r) (a t : ℝ) :
    quad (a • Q) (t • x)=a*t^2*quad Q x := by
  simp [quad,smul_mulVec,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]; ring

/-- Multiplying u by M² and each Q by ρ²M² returns a normalized witness to raw
units; in the paper ρ=2δ and b_j=g_j d_j. The entries z may be variances. -/
theorem rescale_blocks (D : Mat s r) (g : Vec s) (gp : ∀ j,0<g j)
    {ρ M : ℝ} (hp : 0<ρ) (hm : 0<M) (z : Vec s) {u : Vec r} {Q : Fin s → Mat r r}
    (h : momentBlocks (fun j=>g j • D j) 1 1 (fun j=>(g j/(ρ*M))^2*z j) u Q) :
    momentBlocks D ρ M z (M^2 • u) (fun j=>(ρ^2*M^2) • Q j) := by
  obtain ⟨ui,s,pd,budget,p⟩ := h
  refine ⟨fun i=>mul_nonneg (sq_nonneg M) (ui i),?_,fun j=>(pd j).smul (by positivity),?_,?_⟩
  · change ∑ i,M^2*u i≤M^2
    rw [←Finset.mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) (by simpa using s)
  · have bd : (diagonal u-∑ j,Q j).PosSemidef := by simpa using budget
    have eq : ρ^2 • diagonal (M^2 • u)-∑ j,(ρ^2*M^2) • Q j =(ρ^2*M^2) • (diagonal u-∑ j,Q j) := by
      rw [smul_sub,Finset.smul_sum,Matrix.diagonal_smul,smul_smul]
    rw [eq]; exact bd.smul (by positivity)
  · intro j
    have q := p j
    have normalize : quad (Q j) (g j • D j)=(g j)^2*quad (Q j) (D j) := by simpa using quad_scale (Q j) (D j) 1 (g j)
    rw [normalize] at q
    have sq (a : ℝ) : quad (a • Q j) (D j)=a*quad (Q j) (D j) := by simpa using quad_scale (Q j) (D j) a 1
    rw [sq]
    field_simp [hp.ne',hm.ne'] at q
    have pos := sq_pos_of_pos (gp j)
    apply (mul_le_mul_iff_right₀ pos).mp
    nlinarith only [q]
end Paper.Moment
