import Paper.Threshold
/-! Finite Hilbert factorization and the summable cost of geometrically spaced levels. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts JointOuter Matrix Set Sylvester
open scoped RealInnerProductSpace
variable {s r : ℕ}

theorem entries_basis (F : Op s r) (i : Fin s) (j : Fin r) :
    entries F i j=⟪EuclideanSpace.basisFun (Fin s) ℝ i,F (EuclideanSpace.basisFun (Fin r) ℝ j)⟫ := by
  have eq : (action (entries F) (EuclideanSpace.single j 1)) i=entries F i j := by rw [action_coord]; change (entries F*ᵥPi.single j 1) i=_; simp
  rw [action_entries] at eq
  simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using eq.symm

theorem schur_factor_bound {I : Type*} [Fintype I] (D : Mat s r)
    (u : Fin s → I → ℝ) (v : Fin r → I → ℝ) {C : ℝ} (hC : 0≤C)
    (he : ∀ i j, ∑ k, u i k*v j k=D i j)
    (hu : ∀ i, ∑ k, (u i k)^2≤C) (hv : ∀ j, ∑ k, (v j k)^2≤C) :
    ‖schurMultiplier D‖≤C := by
  classical
  let p := Fintype.card I
  let e := Fintype.equivFin I
  let U := fun (i : Fin s) (k : ℕ) => if h : k<p then u i (e.symm ⟨k,h⟩) else 0
  let V := fun (j : Fin r) (k : ℕ) => if h : k<p then v j (e.symm ⟨k,h⟩) else 0
  have conv (f : I → ℝ) : ∑ k : Fin p, f (e.symm k)=∑ k, f k := e.symm.sum_comp f
  have U2 (i) : ∑ k ∈ Finset.range p, (U i k)^2 ≤ C := by
    rw [←Fin.sum_univ_eq_sum_range]; simp only [U,Fin.is_lt,dif_pos]; exact (conv _).le.trans (hu i)
  have V2 (j) : ∑ k ∈ Finset.range p, (V j k)^2 ≤ C := by
    rw [←Fin.sum_univ_eq_sum_range]; simp only [V,Fin.is_lt,dif_pos]; exact (conv _).le.trans (hv j)
  have UV (i j) : ∑ k ∈ Finset.range p, U i k*V j k=D i j := by
    rw [←Fin.sum_univ_eq_sum_range]; simp only [U,V,Fin.is_lt,dif_pos]; exact (conv _).trans (he i j)
  apply ContinuousLinearMap.opNorm_le_bound _ hC; intro Y
  let b := EuclideanSpace.basisFun (Fin s) ℝ
  let c := EuclideanSpace.basisFun (Fin r) ℝ
  have eq : factoredMap b c p U V Y=schurMultiplier D Y := by
    have en : entries (factoredMap b c p U V Y)=D.hadamard (entries Y) := by
      ext i j; rw [entries_basis]
      change ⟪b i,factoredMap b c p U V Y (c j)⟫=D i j*entries Y i j
      rw [factored_entry,UV,entries_basis]
    change _=action (D.hadamard (entries Y))
    rw [←en,action_entries]
  rw [←eq]
  exact factored_bound b c p U V Y hC U2 V2

theorem schur_sub (D B : Mat s r) : schurMultiplier (D-B)=schurMultiplier D-schurMultiplier B := by
  ext Y x j
  change (action ((D-B).hadamard (entries Y)) x) j = (action (D.hadamard (entries Y)) x) j-(action (B.hadamard (entries Y)) x) j
  simp only [action_coord,mulVec,dotProduct,hadamard_apply,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

def weight (R S : ℤ) : ℝ := if S≤R then (2:ℝ)^(S-R) else (2:ℝ)^(R-S)

theorem weight_symm (R S : ℤ) : weight R S=weight S R := by
  by_cases h : R=S
  · rw [h]
  · unfold weight; split_ifs <;> first | rfl | omega

theorem weight_nonneg (R S : ℤ) : 0≤weight R S := by unfold weight; split_ifs <;> positivity

/-- The whole integer lattice costs at most three in each row or column. -/
theorem sum_weight_le_three (R : ℤ) (T : Finset ℤ) : ∑ S∈T, weight R S≤3 := by
  classical
  let K := T.image (fun a => (a-R).natAbs)
  let n := K.sup id+1
  let f := fun (i : ℕ) => (1/(2:ℝ))^i
  have ltN (i) (hi : i∈T) : (i-R).natAbs<n := Nat.lt_succ_of_le <|
    Finset.le_sup (s:=K) (f:=id) (Finset.mem_image_of_mem _ hi)
  have eq (i : ℤ) : weight R i=f (i-R).natAbs := by
    unfold weight f
    by_cases h : i≤R
    · rw [if_pos h]
      rw [one_div,inv_pow,←zpow_natCast,←_root_.zpow_neg]; congr 1; omega
    · rw [if_neg h]
      rw [one_div,inv_pow,←zpow_natCast,←_root_.zpow_neg]; congr 1; omega
  let P := T.filter (R≤·)
  let N := T.filter (·<R)
  have psub : P.image (fun i => (i-R).natAbs) ⊆ Finset.range n := by
    intro j hmem; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hmem; exact Finset.mem_range.mpr (ltN i (Finset.mem_filter.mp hi).1)
  have nsub : N.image (fun i => (i-R).natAbs) ⊆ (Finset.range n).erase 0 := by
    intro j hmem; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_erase]; have hh := (Finset.mem_filter.mp hi).2
    exact ⟨by omega,Finset.mem_range.mpr (ltN i (Finset.mem_filter.mp hi).1)⟩
  have pbound : ∑ i∈P, f (i-R).natAbs ≤ ∑ z∈Finset.range n, f z := by
    rw [←Finset.sum_image (f:=f) (by intro x hx y hy he; have h₁ := (Finset.mem_filter.mp hx).2; have h₂ := (Finset.mem_filter.mp hy).2; dsimp at he; omega : Set.InjOn (fun i : ℤ => (i-R).natAbs) P)]
    exact Finset.sum_le_sum_of_subset_of_nonneg psub (by intros; positivity)
  have nbound : ∑ i∈N, f (i-R).natAbs ≤ ∑ z∈(Finset.range n).erase 0, f z := by
    rw [←Finset.sum_image (f:=f) (by intro x hx y hy he; have h₁ := (Finset.mem_filter.mp hx).2; have h₂ := (Finset.mem_filter.mp hy).2; dsimp at he; omega : Set.InjOn (fun i : ℤ => (i-R).natAbs) N)]
    exact Finset.sum_le_sum_of_subset_of_nonneg nsub (by intros; positivity)
  have merge := Finset.sum_filter_add_sum_filter_not T (p:=fun i => R ≤ i) (fun i => f (i-R).natAbs)
  have zer := Finset.add_sum_erase (Finset.range n) f (Finset.mem_range.mpr (show 0<n by dsimp [n]; omega))
  have bound : ∑ z∈Finset.range n, f z ≤ 2 := sum_geometric_two_le n
  simp only [not_le] at merge
  simp_rw [eq]
  change (∑ i∈P, f (i-R).natAbs)+(∑ i∈N, f (i-R).natAbs)=_ at merge
  rw [←merge]
  have : f 0=1 := by simp [f]
  linarith
end Paper.Threshold



