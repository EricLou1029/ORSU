import Paper.ExactLiftsStatement

/-! Simultaneous contraction and Sylvester-residual lifts in Appendix F. -/
noncomputable section
namespace Paper.JointOuter
open ExactLifts Matrix Set
open scoped MatrixOrder
variable {r s : ℕ}

def residual (G W : Mat s r) : Mat s r := G.hadamard W

/-- Tail coordinates attainable by one common matrix satisfying both budgets. -/
def tailFactors (G : Mat s r) (ρ M : ℝ) : Set (Vec s) :=
  {z | ∃ X : Mat s r, ∃ d : Vec r, contraction X 1 ∧ contraction (residual G X) ρ ∧
    ∑ i, (d i)^2 ≤ M^2 ∧ X *ᵥ d = z}

def tailRows (G : Mat s r) (ρ M : ℝ) (z : Vec s) : Prop :=
  ∃ u : Vec r, (∀ i, 0≤u i) ∧ ∑ i, u i≤M^2 ∧ ∃ W : Mat s r,
    rowBudget W 1 u ∧ rowBudget (residual G W) ρ u ∧ W *ᵥ 1=z

def tailBlocks (G : Mat s r) (ρ M : ℝ) (z : Vec s) : Prop :=
  ∃ u : Vec r, (∀ i, 0≤u i) ∧ ∑ i, u i≤M^2 ∧ ∃ W : Mat s r,
    (fromBlocks (1 : Mat s s) W Wᴴ (diagonal u)).PosSemidef ∧
    (fromBlocks (ρ^2 • (1 : Mat s s)) (residual G W) (residual G W)ᴴ (diagonal u)).PosSemidef ∧
    W *ᵥ 1=z

private def divCols (W : Mat s r) (c : Vec r) : Mat s r := fun j i => W j i/c i

private theorem divCols_contraction (W : Mat s r) (c u : Vec r) (hs : ∀ i,(c i)^2=u i)
    {R : ℝ} (h : rowBudget W R u) : contraction (divCols W c) R := by
  intro x
  have eq (j) : (divCols W c*ᵥx) j = (W*ᵥ(fun i => x i/c i)) j := by
    simp only [mulVec,dotProduct]; apply Finset.sum_congr rfl; intro _ _; dsimp [divCols]; ring
  simp_rw [eq]
  apply le_trans (h _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
  apply Finset.sum_le_sum; intro i _
  by_cases hi : c i=0
  · simp [hi,sq_nonneg]
  · rw [←hs,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hi)]

private theorem multCols_budget (Y : Mat s r) (d : Vec r) {ρ : ℝ} (h : contraction Y ρ) :
    rowBudget (fun j i => Y j i*d i : Mat s r) ρ (fun i => (d i)^2) := by
  intro x
  simpa [mulVec,dotProduct,mul_assoc,mul_pow] using h (fun i => d i*x i)

theorem tailFactors_iff_rows (G : Mat s r) (ρ M : ℝ) (z : Vec s) :
    z∈tailFactors G ρ M ↔ tailRows G ρ M z := by
  constructor
  · rintro ⟨X,d,hX,hG,hd,rfl⟩
    let W : Mat s r := fun j i => X j i*d i
    have eq : residual G W = fun j i => residual G X j i*d i := by
      ext j i; change G j i*(X j i*d i)=(G j i*X j i)*d i; ring
    refine ⟨fun i => (d i)^2,fun i => sq_nonneg _,hd,W,multCols_budget _ _ hX,eq ▸ multCols_budget _ _ hG,?_⟩
    ext j; simp [W,mulVec,dotProduct]
  · rintro ⟨u,hu,hs,W,hw,hg,rfl⟩
    let c := fun i => Real.sqrt (u i)
    have cs (i) : (c i)^2=u i := Real.sq_sqrt (hu i)
    have wz (i) (hi : c i=0) (j) : W j i=0 := by
      have u0 : u i=0 := by rw [←cs,hi]; norm_num
      have h := hw (Pi.single i 1)
      have bound : ∑ k, u k*((Pi.single i (1:ℝ) : Vec r) k)^2=0 := by
        rw [Finset.sum_eq_single i (by intro k _ hki; simp [Pi.single_eq_of_ne hki]) (by simp)]; simp [u0]
      rw [bound,mul_zero] at h
      have hh : ∑ k, (W k i)^2 ≤ 0 := by simpa [Matrix.mulVec_single,Matrix.col] using h
      have hj := (Finset.single_le_sum (f:=fun k => (W k i)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans hh
      nlinarith
    have eq : residual G (divCols W c) = divCols (residual G W) c := by
      ext j i; simp [residual,divCols,hadamard_apply]; ring
    refine ⟨divCols W c,c,divCols_contraction W c u cs hw,eq ▸ divCols_contraction _ c u cs hg,
      by simpa only [cs] using hs,?_⟩
    ext j; simp only [mulVec,dotProduct,Pi.one_apply,mul_one]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : c i=0
    · simp [hi,wz i hi j]
    · exact div_mul_cancel₀ _ hi

theorem tailRows_iff_blocks (G : Mat s r) {ρ : ℝ} (hρ : 0<ρ) (M : ℝ) (z : Vec s) :
    tailRows G ρ M z ↔ tailBlocks G ρ M z := by
  simp only [tailRows,tailBlocks,←block_iff_rowBudget _ _ hρ,←block_iff_rowBudget _ _ zero_lt_one,
    one_pow,one_smul]

def conjugateRow (g : Vec r) (Q : Mat r r) := (diagonal g)*Q*(diagonal g)

def jointSquare (G : Mat s r) (ρ M : ℝ) (z : Vec s) : Prop :=
  ∃ u : Vec r, (∀ i, 0≤u i) ∧ ∑ i, u i≤M^2 ∧ ∃ Q : Fin s → Mat r r,
    (∀ j, (Q j).PosSemidef) ∧ (diagonal u-∑ j,Q j).PosSemidef ∧
    ((ρ^2) • diagonal u-∑ j,conjugateRow (G j) (Q j)).PosSemidef ∧
    ∀ j, (z j)^2≤quad (Q j) 1

private theorem conjpos (g : Vec r) (Q : Mat r r) (hQ : Q.PosSemidef) :
    (conjugateRow g Q).PosSemidef := by
  simpa [conjugateRow,diagonal_conjTranspose] using hQ.conjTranspose_mul_mul_same (diagonal g)

private theorem conjquad (g : Vec r) (Q : Mat r r) (x : Vec r) :
    quad (conjugateRow g Q) x = quad Q (fun i => g i*x i) := by
  have diag (p : Vec r) : diagonal g *ᵥp = fun i => g i*p i := funext (mulVec_diagonal g p)
  simp only [conjugateRow,quad,←mulVec_mulVec,diag]
  simp only [dotProduct]; apply Finset.sum_congr rfl; intro i _; ring

private theorem rankOne_form (w x : Vec r) : quad (vecMulVec w w) x=(w ⬝ᵥ x)^2 := by
  simp [quad,vecMulVec_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_comm x w,pow_two]

private theorem weighted_row (G W : Mat s r) (j : Fin s) (x : Vec r) :
    W j ⬝ᵥ (fun i => G j i*x i) = (residual G W *ᵥ x) j := by
  simp only [residual,mulVec,dotProduct,hadamard_apply]; apply Finset.sum_congr rfl; intro _ _; ring

theorem tailRows_iff_square (G : Mat s r) (ρ M : ℝ) (z : Vec s) :
    tailRows G ρ M z ↔ jointSquare G ρ M z := by
  constructor
  · rintro ⟨u,hu,hs,W,hw,hg,rfl⟩
    let Q := fun j => vecMulVec (W j) (W j)
    have hQ (j) : (Q j).PosSemidef := by simpa [Q] using posSemidef_vecMulVec_self_star (W j)
    refine ⟨u,hu,hs,Q,hQ,?_,(budget_equiv ρ (fun j => conjpos (G j) _ (hQ j))).mpr (fun x => ?_),
      fun j => (rankOne_form (W j) 1).ge⟩
    · simpa using (budget_equiv 1 hQ).mpr (fun x => by simpa [Q,rankOne_form,mulVec] using hw x)
    · simpa only [Q,conjquad,rankOne_form,weighted_row] using hg x
  · rintro ⟨u,hu,hs,Q,hQ,hb,hg,hz⟩
    choose W hW hq using fun j => extract_row (hQ j) 1 (hz j)
    have hw : rowBudget W 1 u := by
      have bound := (budget_equiv 1 hQ).mp (by simpa using hb : (1:ℝ)^2 • diagonal u-∑ j,Q j |>.PosSemidef)
      intro x; exact (Finset.sum_le_sum (fun j _ => hq j x)).trans (bound x)
    refine ⟨u,hu,hs,W,hw,fun x => ?_,funext (fun j => (dotProduct_comm (W j) 1).trans (hW j))⟩
    have bound := (budget_equiv ρ (fun j => conjpos (G j) _ (hQ j))).mp hg x
    simp only [conjquad] at bound
    apply le_trans _ bound
    apply Finset.sum_le_sum; intro j _
    have eq := weighted_row G (show Mat s r from W) j x
    exact eq ▸ hq j _

end Paper.JointOuter
