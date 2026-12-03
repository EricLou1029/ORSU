import Paper.DeepOuter
import Paper.NestedNorm

/-! Row and column reductions for the nesting of the two Appendix F envelopes. -/
noncomputable section
namespace Paper.OuterNesting
open ExactLifts JointOuter DeepOuter Matrix Finset Threshold
variable {r R s S : ℕ}

/-- Sum coordinates with equal retained eigenvalue and assigned to the same reference column. -/
def merge (f : Fin R → Fin r) (v : Vec R) : Vec r :=
  fun t => ∑ i, if f i=t then v i else 0

theorem merge_pairing (f : Fin R → Fin r) (x : Vec r) (v : Vec R) :
    x ⬝ᵥ merge f v=(x ∘ f) ⬝ᵥ v := by
  classical
  simp only [dotProduct,merge,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

theorem merge_mass (f : Fin R → Fin r) (v : Vec R) :
    ∑ t,merge f v t=∑ i,v i := by
  simpa [dotProduct] using merge_pairing f (fun _ => 1) v

theorem merge_budget (f : Fin R → Fin r) {A : Mat S R} {u : Vec R} {ρ : ℝ}
    (hb : rowBudget A ρ u) : rowBudget (fun j => merge f (A j)) ρ (merge f u) := by
  intro x
  have row (j : Fin S) : ((fun j => merge f (A j) : Mat S r)*ᵥx) j=(A*ᵥ(x ∘ f)) j := by
    change merge f (A j) ⬝ᵥ x = A j ⬝ᵥ (x ∘ f)
    rw [dotProduct_comm,merge_pairing,dotProduct_comm]
  have cost := merge_pairing f (fun j => (x j)^2) u
  change _=∑ i,(x (f i))^2*u i at cost
  simpa only [row,dotProduct,Function.comp_apply,mul_comm (merge f u _),mul_comm (u _)] using
    (hb (x ∘ f)).trans_eq (congrArg (ρ^2*·) (by simpa [dotProduct,mul_comm] using cost.symm))

theorem pad_square (e : Fin S ↪ Fin s) (x : Vec S) : ∑ i,(pad e x i)^2=∑ j,(x j)^2 := by
  classical
  calc _ = ∑ i∈univ.image e, (pad e x i)^2 := by
          symm; apply Finset.sum_subset (subset_univ _)
          intro i _ h
          rw [pad_out e x (by simpa using h),zero_pow (by decide)]
       _ = _ := by rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]; simp only [pad_in]

def padRows (e : Fin S ↪ Fin s) (W : Mat S r) : Mat s r :=
  fun j i => pad e (fun t => W t i) j

theorem pad_rows_action (e : Fin S ↪ Fin s) (W : Mat S r) (x : Vec r) :
    padRows e W *ᵥ x=pad e (W*ᵥx) := by
  funext j
  by_cases h : ∃ l,e l=j
  · obtain ⟨l,rfl⟩ := h; simp [padRows,mulVec,dotProduct,pad_in]
  · simp [padRows,mulVec,dotProduct,pad_out e _ h]

theorem pad_rows_budget (e : Fin S ↪ Fin s) {W : Mat S r} {u : Vec r} {ρ : ℝ}
    (h : rowBudget W ρ u) : rowBudget (padRows e W) ρ u := by
  intro x; rw [pad_rows_action,pad_square]; exact h x

/-- The smaller tail has no repeated rows, while the larger head may have multiple tied columns. -/
theorem transfer_factors (f : Fin R → Fin r) (e : Fin S ↪ Fin s) (D : Mat s r) (G : Mat S R)
    (y : Vec S) (z : Vec s) (ρ M : ℝ)
    (h : y∈tailFactors G ρ M)
    (hrow : ∀ j, (z (e j)=0 ∧ ∀ i,D (e j) i=0) ∨ (z (e j)=y j ∧ ∀ i,D (e j) (f i)*G j i=1))
    (hout : ∀ j, (¬∃ t,e t=j) → z j=0) : z∈factors D ρ M := by
  obtain ⟨u,hu,hm,W,_,hb,hv⟩ := (tailFactors_iff_rows _ _ _ _).mp h
  let A := residual G W
  let B : Mat S r := fun j => merge f (A j)
  apply (factors_iff_rowLift _ _ _ _).mpr
  refine ⟨merge f u,fun t => Finset.sum_nonneg (fun i _ => by split_ifs <;> first | exact hu _ | exact le_rfl),
    (merge_mass f u).le.trans hm,padRows e B,pad_rows_budget e (merge_budget f hb),?_⟩
  intro j
  by_cases h : ∃ t,e t=j
  · obtain ⟨t,rfl⟩ := h
    change (∑ i,D (e t) i * pad e (fun l => B l i) (e t))=_
    simp only [pad_in]
    rcases hrow t with ⟨hz,zero⟩|⟨hz,hi⟩
    · simp [zero,hz]
    · rw [hz,←congrFun hv t]
      change D (e t) ⬝ᵥ merge f (A t) = (W*ᵥ 1) t
      rw [merge_pairing]; simp only [mulVec,dotProduct,Function.comp_apply,A,JointOuter.residual,hadamard_apply,Pi.one_apply,mul_one,←mul_assoc,hi,one_mul]
  · change (∑ i,D j i * pad e (fun l => B l i) j)=_
    simp [pad_out e _ h,hout j h]

end Paper.OuterNesting
