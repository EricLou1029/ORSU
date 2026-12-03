import Paper.JointOuterCoordinates

/-! Finite LMI certificates for the original outer set, including δ=0. -/
noncomputable section
namespace Paper.JointOuter
open ExactLifts Matrix ScalarPrice PaperGeometry Set
variable {n r s : ℕ}

/-- Equivalently scale the bottom-right diagonal block; its entries depend
linearly on the budget variables even at perturbation radius zero. -/
def uniformTailBlocks (G : Mat s r) (ρ M : ℝ) (z : Vec s) : Prop :=
  ∃ u : Vec r, (∀ i, 0≤u i) ∧ ∑ i, u i≤M^2 ∧ ∃ W : Mat s r,
    (fromBlocks (1:Mat s s) W Wᴴ (diagonal u)).PosSemidef ∧
    (fromBlocks (1:Mat s s) (residual G W) (residual G W)ᴴ (ρ^2 • diagonal u)).PosSemidef ∧ W*ᵥ1=z

theorem tailRows_iff_uniform (G : Mat s r) (ρ M : ℝ) (z : Vec s) :
    tailRows G ρ M z ↔ uniformTailBlocks G ρ M z := by
  have eq (W : Mat s r) (u : Vec r) : rowBudget W ρ u ↔ rowBudget W 1 (fun i => ρ^2*u i) := by
    simp only [rowBudget,one_pow,one_mul,Finset.mul_sum,mul_assoc]
  have first (W : Mat s r) (u : Vec r) := block_iff_rowBudget W u (ρ:=1) zero_lt_one
  simp only [one_pow,one_smul] at first
  have second (W : Mat s r) (u : Vec r) :
      (fromBlocks (1:Mat s s) W Wᴴ (ρ^2 • diagonal u)).PosSemidef ↔ rowBudget W ρ u := by
    rw [eq,←first,←diagonal_smul]; rfl
  simp only [uniformTailBlocks,tailRows,second,first]

def ballBlock (z : Space n) (M : ℝ) :=
  let W : Mat n 1 := fun j _ => z j
  fromBlocks (1 : Mat n n) W Wᴴ (diagonal (fun _ : Fin 1 => M^2))

theorem ballBlock_iff (z : Space n) {M : ℝ} (hM : 0≤M) :
    (ballBlock z M).PosSemidef ↔ ‖z‖≤M := by
  let W : Mat n 1 := fun j _ => z j
  have h := block_iff_rowBudget W (fun _ : Fin 1 => M^2) (ρ:=1) zero_lt_one
  simp only [one_pow,one_smul] at h
  change (fromBlocks (1:Mat n n) W Wᴴ (diagonal fun _ : Fin 1 => M^2)).PosSemidef ↔ _
  rw [h,←sq_le_sq₀ (norm_nonneg z) hM,EuclideanSpace.real_norm_sq_eq]
  constructor
  · intro hb
    simpa [W,mulVec,dotProduct] using hb (fun _ => 1)
  · intro hz x
    have hj (j) : (W*ᵥx) j=z j*x 0 := by simp [W,mulVec,dotProduct]
    simpa [hj,mul_pow,←Finset.sum_mul] using mul_le_mul_of_nonneg_right hz (sq_nonneg (x 0))

/-- Every condition on a fixed original-space point is affine in the
unknown matrix and its diagonal budget, or an affine positive-semidefinite block. -/
theorem opBody_finite_sdp (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (a : Vec r) (b : Vec s) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) (x : Space n) :
    x∈opBody e (coordDiag a) (coordDiag b) δ M ↔
      (ballBlock x M).PosSemidef ∧ uniformTailBlocks (gapMatrix a b) (2*δ) M (e x).snd.ofLp := by
  rw [opBody_iff_tailFactors e a b hd hm,ballBlock_iff _ hm,tailFactors_iff_rows,tailRows_iff_uniform]

end Paper.JointOuter
