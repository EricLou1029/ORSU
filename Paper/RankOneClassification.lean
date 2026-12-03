import Paper.RankOneSimple

/-! Proposition 6.3. With zero-based frame indices, the first index after the top
eigenvalue block equals the multiplicity of the top eigenvalue. -/
noncomputable section
namespace Paper
open ScalarPrice Set
open scoped ENNReal

/-- The price, expressed in the manuscript's multiplicity and adjacent gap.
This value also equals the supremum over all scalar experiments. -/
theorem separated_top_scalar_price {n : ℕ} {A : Endom (n+1)}
    {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}
    (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin (n+1))
    (multiplicity : ∀ i, a i = a 0 ↔ i < k)
    {δ M : ℝ} (hδ : 0 < δ) (hgap : 2*δ < a 0-a k) (hM : 0 < M) :
    let K := covarianceClass A 0 δ M
    dilationPrice K = (if k.val = 1 then 2 else 1) ∧
      allPrice K = (if k.val = 1 then 2 else 1) := by
  let K := covarianceClass A (0 : Fin (n+1)) δ M
  have hk : (0 : Fin (n+1)) < k := (multiplicity 0).mp rfl
  have pos : 0 < k.val := hk
  have gapBelow (i : Fin (n+1)) (hi : k ≤ i) : a 0-a k ≤ a 0-a i :=
    sub_le_sub_left (hf.2.1 hi) _
  have classification : allPrice K = (if k.val = 1 then 2 else 1) := by
    split_ifs with hk1
    · apply simpleTop_price hA hf hδ hgap (j := k) _ (ne_of_gt hk) rfl hM
      intro i hi
      have nonzero : i.val ≠ 0 := fun h => hi (Fin.ext h)
      apply gapBelow
      change k.val ≤ i.val
      omega
    · let j : Fin (n+1) := ⟨1,by omega⟩
      have hj : j < k := by change 1 < k.val; omega
      apply repeatedTop_price hA hf hδ hgap _ (j := j) (by intro e; have := congrArg Fin.val e; simp [j] at this)
        ((multiplicity _).mpr hj) hM
      intro i
      rcases lt_or_ge i k with h | h
      · exact Or.inl ((multiplicity i).mpr h)
      · exact Or.inr (gapBelow i h)
  have eqs := exact_scalar_linearization_price (K := K) covarianceClass_compact
    ⟨0,zero_mem_covarianceClass hA hδ.le hM.le⟩ (fun _ => covarianceClass_neg) covarianceClass_star
  exact ⟨((eqs.1.trans eqs.2.1).symm).trans classification,classification⟩

end Paper
