import Paper.OuterNestingFactors
import Paper.JointOuter
import Paper.DeepOuterDegenerate

/-! Inclusion of the concrete joint envelope in the deep-tail envelope across a tied cutoff. -/
noncomputable section
namespace Paper.OuterNesting
open ExactLifts JointOuter DeepOuter ScalarPrice Set PaperGeometry
open scoped Pointwise RealInnerProductSpace
variable {n R S r s : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

def jointBody (hv : Orthonormal ℝ v) (I : Fin R ⊕ Fin S ≃ Fin n) (a : Fin n → ℝ) (δ M : ℝ) :=
  opBody (frameSplit hv I) (coordDiag (fun i => a (I (.inl i)))) (coordDiag (fun j => a (I (.inr j)))) δ M

def deepBody (hv : Orthonormal ℝ v) (I : Fin r ⊕ Fin s ≃ Fin n) (a : Fin n → ℝ) (k : Fin n) (δ M : ℝ) :=
  body (frameSplit hv I) (fun i => a (I (.inl i))) (fun j => a (I (.inr j))) (a k-2*δ) δ M

theorem joint_subset_deep (hf : OrderedFrame A v a) (k : Fin n)
    (I : Fin R ⊕ Fin S ≃ Fin n) (J : Fin r ⊕ Fin s ≃ Fin n)
    (bigHead : ∀ i,a k≤a (I (.inl i))) (bigTail : ∀ j,a (I (.inr j))<a k)
    (head : ∀ i,J (.inl i)≤k) (tail : ∀ j,k<J (.inr j))
    {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) :
    jointBody hf.1 I a δ M ⊆ deepBody hf.1 J a k δ M := by
  classical
  have ref (z : Fin n) (hz : z≤k) : ∃ i : Fin r, J (.inl i)=z := by
    obtain ⟨i,rfl⟩ := J.surjective z; cases i with
    | inl i => exact ⟨i,rfl⟩
    | inr i => exact (not_le.mpr (tail i) hz).elim
  have chooseHead (i : Fin R) : ∃ t : Fin r, a (J (.inl t))=a (I (.inl i)) := by
    by_cases h : I (.inl i)≤k
    · obtain ⟨u,hu⟩ := ref _ h; exact ⟨u,congrArg a hu⟩
    · obtain ⟨u,hu⟩ := ref k le_rfl
      exact ⟨u,(congrArg a hu).trans ((bigHead i).antisymm (hf.2.1 (le_of_not_ge h)))⟩
  choose f hF using chooseHead
  have chooseTail (j : Fin S) : ∃ y : Fin s, J (.inr y)=I (.inr j) := by
    obtain ⟨u,hu⟩ := J.surjective (I (.inr j))
    cases u with
    | inr t => exact ⟨t,hu⟩
    | inl t =>
      have p := hf.2.1 (head t); rw [hu] at p
      exact (not_le.mpr (bigTail j) p).elim
  choose g hg using chooseTail
  let e : Fin S ↪ Fin s := ⟨g,fun x y h =>
    Sum.inr.inj (I.injective ((hg x).symm.trans ((congrArg (fun u => J (.inr u)) h).trans (hg y))))⟩
  intro x hx
  obtain ⟨bound,hz⟩ := (opBody_iff_tailFactors (frameSplit hf.1 I) _ _ hd hm x).mp hx
  refine ⟨bound,transfer_factors f e _ _ _ _ _ _ hz ?_ ?_⟩
  · intro j
    have eq : J (.inr (e j))=I (.inr j) := hg j
    by_cases d : a (I (.inr j)) < a k-2*δ
    · apply Or.inr; constructor
      · simp only [mask,eq,d,if_true,tail_coordinate]
      · intro i
        have pos : 0<a (I (.inl i))-a (I (.inr j)) := sub_pos.mpr ((bigTail j).trans_le (bigHead i))
        simp [DeepOuter.symbol,gapMatrix,eq,d,hF,pos.ne']
    · apply Or.inl
      simp [mask,DeepOuter.symbol,eq,d]
  · intro j h
    have no : ¬ a (J (.inr j)) < a k-2*δ := by
      intro low
      obtain ⟨u,hu⟩ := I.surjective (J (.inr j))
      cases u with
      | inl t => rw [←hu] at low; linarith [bigHead t]
      | inr t => exact h ⟨t,Sum.inr.inj (J.injective ((hg t).trans hu))⟩
    simp [mask,no]

/-- The three inclusions in Appendix F, with both index partitions and the original covariance class. -/
theorem joint_nesting (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (I : Fin R ⊕ Fin S ≃ Fin n) (J : Fin r ⊕ Fin s ≃ Fin n)
    (bigHead : ∀ i,a k≤a (I (.inl i))) (bigTail : ∀ j,a (I (.inr j))<a k)
    (head : ∀ i,J (.inl i)≤k) (tail : ∀ j,k<J (.inr j))
    {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) :
    let C := jointBody hf.1 I a δ M
    let D := deepBody hf.1 J a k δ M
    let K := covarianceClass A k δ M
    C⊆D ∧ D⊆(3:ℝ) • convexHull ℝ K ∧ (3:ℝ) • convexHull ℝ K⊆(3:ℝ) • C := by
  intro C D K
  refine ⟨joint_subset_deep hf k I J bigHead bigTail head tail hd hm,?_,?_⟩
  · intro x hx
    by_cases hM : M=0
    · have h0 : x=0 := norm_le_zero_iff.mp (by simpa [hM] using hx.1)
      refine ⟨0,subset_convexHull ℝ K (zero_mem_covarianceClass hA hd hm),?_⟩
      simp [h0]
    · exact (mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (3:ℝ)≠0) _ _).mpr
        (((body_geometry hA hf k J head tail hd (lt_of_le_of_ne hm (Ne.symm hM))).2 x hx).2)
  · apply Set.smul_set_mono
    exact convexHull_min (frameSplit_sandwich hA hf k I bigHead bigTail).1
      (opBody_compact_convex (frameSplit hf.1 I) _ _ hd hm).2

end Paper.OuterNesting
