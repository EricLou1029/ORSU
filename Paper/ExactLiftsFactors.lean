import Paper.ExactLifts

/-! Exact factor and block-matrix representations, including zero columns. -/
noncomputable section
namespace Paper.ExactLifts
open Matrix Set
open scoped MatrixOrder
variable {r s : ℕ}

def contraction (Y : Mat s r) (ρ : ℝ) : Prop :=
  ∀ x : Vec r, ∑ j, ((Y *ᵥ x) j)^2 ≤ ρ^2 * ∑ i, (x i)^2

/-- The Schur-product factor set with operator budget ρ and vector budget M. -/
def factors (D : Mat s r) (ρ M : ℝ) : Set (Vec s) :=
  {z | ∃ Y : Mat s r, ∃ c : Vec r, contraction Y ρ ∧ ∑ i, (c i)^2 ≤ M^2 ∧
    ∀ j, ∑ i, D j i * Y j i * c i = z j}

def linearLift (D : Mat s r) (ρ M : ℝ) (z : Vec s) : Prop :=
  ∃ u : Vec r, (∀ i, 0≤u i) ∧ ∑ i, u i≤M^2 ∧ ∃ W : Mat s r,
    (fromBlocks (ρ^2 • (1: Mat s s)) W Wᴴ (diagonal u)).PosSemidef ∧
      ∀ j, D j ⬝ᵥ W j=z j

theorem block_iff_rowBudget (W : Mat s r) (u : Vec r) {ρ : ℝ} (hρ : 0<ρ) :
    (fromBlocks (ρ^2 • (1: Mat s s)) W Wᴴ (diagonal u)).PosSemidef ↔ rowBudget W ρ u := by
  have h2 := sq_pos_of_pos hρ
  let A := ρ^2 • (1 : Mat s s)
  have hA : A.PosDef := by
    change (ρ^2 • (1 : Mat s s)).PosDef
    rw [←diagonal_one,←diagonal_smul]; apply PosDef.diagonal; simpa using fun _ : Fin s => h2
  let _ := hA.isUnit.invertible
  let _ := invertibleOfNonzero h2.ne'
  change (fromBlocks A W Wᴴ (diagonal u)).PosSemidef ↔ _
  rw [hA.fromBlocks₁₁]
  have hInv : A⁻¹ = (ρ^2)⁻¹ • (1 : Mat s s) := by
    dsimp [A]; rw [Matrix.inv_smul _ _ (by simp)]; simp [invOf_eq_inv]
  rw [hInv,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  have herm : (diagonal u - (ρ^2)⁻¹ • (Wᴴ*W)).IsHermitian :=
    (isHermitian_diagonal u).sub ((posSemidef_conjTranspose_mul_self W).1.smul (IsSelfAdjoint.all _))
  rw [posSemidef_iff_dotProduct_mulVec,and_iff_right herm]
  have hd (x : Vec r) : x ⬝ᵥ diagonal u *ᵥ x = ∑ i, u i*(x i)^2 := by
    simp [dotProduct,Matrix.mulVec_diagonal,pow_two,mul_left_comm]
  have sor (x : Vec r) : (W*ᵥx) ⬝ᵥ (W*ᵥx) = ∑ j, ((W*ᵥx) j)^2 := by simp [dotProduct,pow_two]
  simp only [star_trivial,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    hd,gram_form,sor,sub_nonneg,rowBudget]
  apply forall_congr'; intro x
  rw [←div_eq_inv_mul,div_le_iff₀ h2,mul_comm]

theorem rowLift_iff_linearLift (D : Mat s r) {ρ : ℝ} (hρ : 0<ρ) (M : ℝ) (z : Vec s) :
    rowLift D ρ M z ↔ linearLift D ρ M z := by
  simp only [rowLift,linearLift,block_iff_rowBudget _ _ hρ]

theorem factors_iff_rowLift (D : Mat s r) (ρ M : ℝ) (z : Vec s) :
    z ∈ factors D ρ M ↔ rowLift D ρ M z := by
  constructor
  · rintro ⟨Y,c,hY,hc,he⟩
    let W : Mat s r := fun j i => Y j i*c i
    refine ⟨fun i => (c i)^2, fun i => sq_nonneg _,hc,W,fun x => ?_,fun j => ?_⟩
    · have eq (j) : (W*ᵥx) j = (Y*ᵥ(fun i => c i*x i)) j := by simp [W,mulVec,dotProduct,mul_assoc]
      simpa [eq,mul_pow] using hY (fun i => c i*x i)
    · simpa [W,dotProduct,mul_assoc] using he j
  · rintro ⟨u,hu,hs,W,hw,he⟩
    let c := fun i => Real.sqrt (u i)
    have cs (i) : (c i)^2=u i := Real.sq_sqrt (hu i)
    have hz (i) (hi : c i=0) (j) : W j i=0 := by
      have u0 : u i=0 := by rw [←cs,hi]; norm_num
      have h := hw (Pi.single i 1)
      simp only [Matrix.mulVec_single] at h
      have bound : ∑ k, u k*((Pi.single i (1:ℝ) : Vec r) k)^2=0 := by
        rw [Finset.sum_eq_single i (by intro k _ hki; simp [Pi.single_eq_of_ne hki]) (by simp)]
        simp [u0]
      rw [bound,mul_zero] at h
      have hh : ∑ k, (W k i)^2 ≤ 0 := by simpa [Matrix.col] using h
      have hj := (Finset.single_le_sum (f:=fun k => (W k i)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans hh
      nlinarith
    let Y : Mat s r := fun j i => W j i/(c i)
    have eq (j i) : Y j i*c i = W j i := by
      by_cases h : c i=0
      · simp [h,hz i h j]
      · exact div_mul_cancel₀ _ h
    refine ⟨Y,c,fun x => ?_,by simpa only [cs] using hs,fun j => ?_⟩
    · have mul (j) : (Y*ᵥx) j = (W*ᵥ(fun i => x i/c i)) j := by
        simp only [mulVec,dotProduct]
        apply Finset.sum_congr rfl; intro i _; dsimp [Y]; ring
      calc ∑ j, ((Y*ᵥx) j)^2 = _ := by simp_rw [mul]
           _ ≤ _ := hw (fun i => x i/c i)
           _ ≤ _ := by
             apply mul_le_mul_of_nonneg_left _ (sq_nonneg ρ)
             apply Finset.sum_le_sum; intro i _
             by_cases h : c i=0
             · simp [h,sq_nonneg]
             · rw [←cs,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 h)]
    · simpa only [mul_assoc,eq,dotProduct] using he j

end Paper.ExactLifts
