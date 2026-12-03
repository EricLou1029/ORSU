import Paper.WeightedSylvester
import Paper.TriangularFactors

/-! A Schur factorization estimate and the dimension bound for nested threshold masks. -/
noncomputable section
namespace Paper.Sylvester
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem diag_symm (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) (x y : E) :
    ⟪diagonal b d x,y⟫ = ⟪x,diagonal b d y⟫ := by
  simp only [diagonal,sum_apply,sum_inner,inner_sum,smul_apply,
    InnerProductSpace.rankOne_apply,real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x (b i)]
  ring

private theorem diag_energy (b : OrthonormalBasis ι ℝ E) {p : ℕ} (d : ι → ℕ → ℝ)
    {C : ℝ} (hh : ∀ i, ∑ k ∈ Finset.range p, d i k ^ 2 ≤ C) (x : E) :
    ∑ k ∈ Finset.range p, ‖diagonal b (d · k) x‖^2 ≤ C*‖x‖^2 := by
  calc _ = ∑ k ∈ Finset.range p, ∑ i, (d i k)^2 * ⟪b i,x⟫^2 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← b.sum_sq_inner_right (diagonal b (d · k) x)]
          simp_rw [diagonal_coord,mul_pow]
       _ = ∑ i, (∑ k ∈ Finset.range p, (d i k)^2) * ⟪b i,x⟫^2 := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
       _ ≤ ∑ i, C*⟪b i,x⟫^2 := Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (hh i) (sq_nonneg _))
       _ = _ := by rw [← Finset.mul_sum,b.sum_sq_inner_right]

def factoredMap (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ V)
    (p : ℕ) (u : ι → ℕ → ℝ) (v : κ → ℕ → ℝ) (F : V →L[ℝ] E) : V →L[ℝ] E :=
  ∑ k ∈ Finset.range p, (diagonal b (u · k)).comp (F.comp (diagonal c (v · k)))

theorem factored_entry (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ V)
    (p : ℕ) (u : ι → ℕ → ℝ) (v : κ → ℕ → ℝ) (F : V →L[ℝ] E) (i : ι) (j : κ) :
    ⟪b i, factoredMap b c p u v F (c j)⟫ =
      (∑ k ∈ Finset.range p, u i k*v j k)*⟪b i,F (c j)⟫ := by
  simp only [factoredMap,sum_apply,inner_sum,ContinuousLinearMap.comp_apply,diagonal_coord,
    diagonal_basis,map_smul,real_inner_smul_right,Finset.sum_mul,mul_assoc,mul_left_comm]

theorem factored_bound (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ V)
    (p : ℕ) (u : ι → ℕ → ℝ) (v : κ → ℕ → ℝ) (F : V →L[ℝ] E) {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ i, ∑ k ∈ Finset.range p, u i k^2 ≤ C)
    (hv : ∀ j, ∑ k ∈ Finset.range p, v j k^2 ≤ C) :
    ‖factoredMap b c p u v F‖ ≤ C*‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (mul_nonneg hC (norm_nonneg _))
  intro x y hx hy
  change ⟪factoredMap b c p u v F x,y⟫ ≤ _
  simp only [factoredMap,sum_apply,sum_inner,ContinuousLinearMap.comp_apply,diag_symm]
  let a := fun k => ‖diagonal c (v · k) x‖
  let d := fun k => ‖diagonal b (u · k) y‖
  have ea : ∑ k ∈ Finset.range p, a k^2 ≤ C := by simpa [a,hx] using diag_energy c v hv x
  have ed : ∑ k ∈ Finset.range p, d k^2 ≤ C := by simpa [d,hy] using diag_energy b u hu y
  have ad : ∑ k ∈ Finset.range p, a k*d k ≤ C := by
    have ht : ∑ k ∈ Finset.range p, 2*(a k*d k) ≤
        ∑ k ∈ Finset.range p, (a k^2 + d k^2) := Finset.sum_le_sum (fun k _ => by
      nlinarith only [sq_nonneg (a k-d k)])
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at ht
    linarith
  calc _ ≤ ∑ k ∈ Finset.range p, ‖F‖*(a k*d k) := by
          apply Finset.sum_le_sum
          intro k _
          calc _ ≤ ‖F (diagonal c (v · k) x)‖*d k := real_inner_le_norm _ _
               _ ≤ (‖F‖*a k)*d k := mul_le_mul_of_nonneg_right (F.le_opNorm _) (norm_nonneg _)
               _ = _ := by ring
       _ = ‖F‖*∑ k ∈ Finset.range p, a k*d k := Finset.mul_sum .. |>.symm
       _ ≤ _ := by rw [mul_comm C]; gcongr


/-- The lower triangular truncation in two orthonormal bases obeys the
factorization bound (G.4). -/
theorem triangular_truncation_bound {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (c : OrthonormalBasis (Fin d) ℝ V) (F : V →L[ℝ] E) :
    ∃ T : V →L[ℝ] E, (∀ i j, ⟪b i,T (c j)⟫ = if j ≤ i then ⟪b i,F (c j)⟫ else 0) ∧
      ‖T‖ ≤ beta d*‖F‖ := by
  let u := fun (i : Fin d) => prefixLeft (i.val+1)
  let v := fun (j : Fin d) => prefixRight j.val
  refine ⟨factoredMap b c d u v F,?_,
    factored_bound b c d u v F (beta_nonneg _) (fun i => prefixLeft_sq i.isLt)
      (fun j => prefixRight_sq _ _)⟩
  intro i j
  rw [factored_entry]
  change (∑ k ∈ Finset.range d, prefixLeft (i.val+1) k * prefixRight j.val k)*_ = _
  rw [prefix_factor i.isLt]
  by_cases hij : j ≤ i
  · simp [hij,show j.val < i.val+1 from Nat.lt_succ_of_le hij]
  · simp [hij,show ¬ j.val < i.val+1 from fun h => hij (Nat.le_of_lt_succ h)]

private theorem prefix_length {n : ℕ} (P : Fin n → Prop)
    (hp : ∀ i j, i ≤ j → P j → P i) :
    ∃ q ≤ n, ∀ j, P j ↔ j.val < q := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun j => Fin.elim0 j⟩
  | succ n ih =>
    by_cases h : P (Fin.last n)
    · exact ⟨n+1,le_rfl,fun j => iff_of_true (hp _ _ (Fin.le_last j) h) j.isLt⟩
    obtain ⟨q,hq,he⟩ := ih (fun i => P i.castSucc) (fun i j hij => hp _ _ (Fin.castSucc_le_castSucc_iff.mpr hij))
    refine ⟨q,hq.trans (Nat.le_succ n),?_⟩
    intro j
    induction j using Fin.lastCases with
    | last => simpa [h] using hq
    | cast i => exact he i

/-- Each nested threshold mask has Schur norm at most β(minimum of the two
dimensions). Left and right factorisations handle rectangular arrays directly. -/
theorem threshold_bound {s r : ℕ} (b : OrthonormalBasis (Fin s) ℝ E)
    (c : OrthonormalBasis (Fin r) ℝ V) (w : Fin s → Fin r → ℝ)
    (hrow : ∀ j, Antitone (w · j)) (hcol : ∀ i, Monotone (w i))
    (F : V →L[ℝ] E) (t : ℝ) :
    ∃ R : V →L[ℝ] E, (∀ i j, ⟪b i,R (c j)⟫ = (if t ≤ w i j then 1 else 0)*⟪b i,F (c j)⟫) ∧
      ‖R‖ ≤ beta (min s r)*‖F‖ := by
  classical
  by_cases hd : s ≤ r
  · have lengths j := prefix_length (fun i => t ≤ w i j) (fun i k h h' => h'.trans (hrow j h))
    choose q hq hspec using lengths
    let u := fun (i : Fin s) => prefixRight i.val
    let v := fun (j : Fin r) => prefixLeft (q j)
    refine ⟨factoredMap b c s u v F,?_,?_⟩
    · intro i j
      rw [factored_entry]
      congr 1
      simpa only [u,v,mul_comm,hspec j i] using prefix_factor (hq j) i.val
    · rw [min_eq_left hd]
      exact factored_bound b c s u v F (beta_nonneg _) (fun _ => prefixRight_sq _ _)
        (fun j => prefixLeft_sq (hq j))
  · have lengths i := prefix_length (fun j : Fin r => t ≤ w i j.rev)
        (fun k j h h' => h'.trans (hcol i (Fin.rev_le_rev.mpr h)))
    choose q hq hspec using lengths
    let u := fun (i : Fin s) => prefixLeft (q i)
    let v := fun (j : Fin r) => prefixRight j.rev.val
    refine ⟨factoredMap b c r u v F,?_,?_⟩
    · intro i j
      have hit : t ≤ w i j ↔ j.rev.val < q i := by simpa using hspec i j.rev
      simp only [factored_entry,u,v,hit,prefix_factor (hq i) j.rev.val]
    · rw [min_eq_right (le_of_not_ge hd)]
      exact factored_bound b c r u v F (beta_nonneg _) (fun i => prefixLeft_sq (hq i))
        (fun _ => prefixRight_sq _ _)

/-- Finite layer-cake decomposition of an entrywise weight in [0,1] into its
nested threshold masks. Equal weight levels occur only once in the finite sum. -/
theorem nested_weight_bound {s r : ℕ} (b : OrthonormalBasis (Fin s) ℝ E)
    (c : OrthonormalBasis (Fin r) ℝ V) (w : Fin s → Fin r → ℝ)
    (hrow : ∀ j, Antitone (w · j)) (hcol : ∀ i, Monotone (w i))
    (hw : ∀ i j, w i j ∈ Icc 0 1) (Y F : V →L[ℝ] E)
    (he : ∀ i j, ⟪b i,Y (c j)⟫ = w i j * ⟪b i,F (c j)⟫) :
    ‖Y‖ ≤ beta (min s r)*‖F‖ := by
  classical
  let C := beta (min s r)*‖F‖
  have hC : 0 ≤ C := mul_nonneg (beta_nonneg _) (norm_nonneg F)
  have layers (S : Finset ℝ) (lo : ℝ) (hlo : lo ≤ 1)
      (hlevels : ∀ a ∈ S, lo < a ∧ a ≤ 1) (hcover : ∀ i j, lo < w i j → w i j ∈ S) :
      ∃ R : V →L[ℝ] E,
        (∀ i j, ⟪b i,R (c j)⟫ = max (w i j-lo) 0 * ⟪b i,F (c j)⟫) ∧
        ‖R‖ ≤ (1-lo)*C := by
    induction S using Finset.induction_on_min generalizing lo with
    | empty =>
      refine ⟨0,?_,by simpa using mul_nonneg (sub_nonneg.mpr hlo) hC⟩
      intro i j
      have hi : w i j ≤ lo := le_of_not_gt (fun h => Finset.notMem_empty _ (hcover i j h))
      simp [max_eq_right (sub_nonpos.mpr hi)]
    | insert a S hmin ih =>
      obtain ⟨la,a1⟩ := hlevels a (Finset.mem_insert_self _ _)
      obtain ⟨R,hr,hn⟩ := ih a a1 (fun z hz => ⟨hmin z hz,(hlevels z (Finset.mem_insert_of_mem hz)).2⟩)
        (fun i j hij => (Finset.mem_insert.mp (hcover i j (la.trans hij))).resolve_left hij.ne')
      obtain ⟨B,hb,hnB⟩ := threshold_bound b c w hrow hcol F a
      refine ⟨(a-lo) • B + R,?_,?_⟩
      · intro i j
        simp only [add_apply,smul_apply,inner_add_right,real_inner_smul_right,hb,hr]
        by_cases ha : a ≤ w i j
        · rw [if_pos ha,max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr (la.le.trans ha))]
          ring
        · have hi : w i j ≤ lo := by
            by_contra! bad
            rcases Finset.mem_insert.mp (hcover i j bad) with eq | key
            · exact ha eq.ge
            · exact ha (hmin _ key).le
          rw [if_neg ha,max_eq_right (sub_nonpos.mpr hi),max_eq_right (sub_nonpos.mpr (hi.trans la.le))]
          ring
      · calc _ ≤ ‖(a-lo) • B‖ + ‖R‖ := norm_add_le _ _
             _ ≤ (a-lo)*C + (1-a)*C := by
               rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr la.le)]
               gcongr
             _ = _ := by ring
  let vals := (Finset.univ : Finset (Fin s × Fin r)).image (fun ij => w ij.1 ij.2)
  let S := vals.filter (0 < ·)
  obtain ⟨R,hr,hn⟩ := layers S 0 zero_le_one (by
    intro a ha
    obtain ⟨hval,hpos⟩ := Finset.mem_filter.mp ha
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hval
    exact ⟨hpos,(hw _ _).2⟩) (fun i j hij =>
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩,hij⟩)
  have eq : R = Y := entry_ext b c (fun i j => by rw [hr,he,sub_zero,max_eq_left (hw i j).1])
  simpa [eq,C] using hn


theorem weight_dimension {s r : ℕ} (b : OrthonormalBasis (Fin s) ℝ E)
    (c : OrthonormalBasis (Fin r) ℝ V) (g : Fin s → ℝ) (h : Fin r → ℝ)
    (gp : ∀ i, 0 < g i) (hp : ∀ j, 0 ≤ h j) (gm : Antitone g) (hm : Antitone h)
    (Y F : V →L[ℝ] E)
    (he : ∀ i j, ⟪b i,Y (c j)⟫ = weight (g i) (h j)*⟪b i,F (c j)⟫) :
    ‖Y‖ ≤ beta (min s r)*‖F‖ := by
  have pos i j : 0 < g i+h j := add_pos_of_pos_of_nonneg (gp i) (hp j)
  apply nested_weight_bound b c (fun i j => weight (g i) (h j)) _ _ _ _ _ he
  · intro j i k hik
    apply (div_le_div_iff₀ (pos k j) (pos i j)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (gm hik) (hp j)]
  · intro i j k hjk
    apply (div_le_div_iff₀ (pos i j) (pos i k)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hm hjk) (gp i).le]
  · intro i j
    exact ⟨div_nonneg (gp i).le (pos i j).le,
      (div_le_one (pos i j)).mpr (le_add_of_nonneg_right (hp j))⟩

/-- The dimension form of Lemma B.3 with the exact central-binomial coefficient
sum β(min(s,r)). Both zero-dimensional cases are included. -/
theorem weighted_sylvester_dimension {s r : ℕ} (G : Endom s) (H : Endom r)
    (hG : G.IsPositive) (hGpos : ∀ x ≠ 0, 0 < ⟪x,G x⟫) (hH : H.IsPositive)
    (X F : Space r →L[ℝ] Space s) (heq : G.comp X + X.comp H = F) :
    ‖G.comp X‖ ≤ beta (min s r)*‖F‖ := by
  let hs := hG.toLinearMap.isSymmetric
  let ht := hH.toLinearMap.isSymmetric
  let b := hs.eigenvectorBasis finrank_euclideanSpace_fin
  let c := ht.eigenvectorBasis finrank_euclideanSpace_fin
  let g := hs.eigenvalues finrank_euclideanSpace_fin
  let h := ht.eigenvalues finrank_euclideanSpace_fin
  have be i : G (b i) = g i • b i := hs.apply_eigenvectorBasis _ i
  have ce j : H (c j) = h j • c j := ht.apply_eigenvectorBasis _ j
  have gp i : 0 < g i := by
    simpa [be,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
      using hGpos (b i) (b.orthonormal.ne_zero i)
  have hp j : 0 ≤ h j := by
    simpa [ce,real_inner_smul_right,real_inner_self_eq_norm_sq,c.orthonormal.norm_eq_one]
      using hH.inner_nonneg_right (c j)
  exact weight_dimension b c g h gp hp (hs.eigenvalues_antitone _) (ht.eigenvalues_antitone _)
    _ _ (sylvester_entries G H hG.isSymmetric b c g h be ce gp hp X F heq)

end Paper.Sylvester

