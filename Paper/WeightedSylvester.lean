import Paper.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The spectral-spread estimate for the weighted Sylvester equation (Lemma B.3). -/
noncomputable section
namespace Paper.Sylvester
open Set ScalarPrice
open scoped RealInnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def diagonal (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) : E →L[ℝ] E :=
  ∑ i, d i • InnerProductSpace.rankOne ℝ (b i) (b i)

theorem diagonal_basis (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) (i : ι) :
    diagonal b d (b i) = d i • b i := by
  classical
  unfold diagonal
  rw [sum_apply,Finset.sum_eq_single i]
  · simp [InnerProductSpace.rankOne_apply,b.orthonormal.norm_eq_one]
  · intro j _ hji
    simp [InnerProductSpace.rankOne_apply,orthonormal_iff_ite.mp b.orthonormal,hji]
  · simp

theorem diagonal_coord (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) (i : ι) (x : E) :
    ⟪b i,diagonal b d x⟫ = d i * ⟪b i,x⟫ := by
  classical
  unfold diagonal
  rw [sum_apply,inner_sum,Finset.sum_eq_single i]
  · simp [InnerProductSpace.rankOne_apply,real_inner_smul_right,b.orthonormal.norm_eq_one]
  · intro j _ hji
    simp [InnerProductSpace.rankOne_apply,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal,Ne.symm hji]
  · simp

theorem norm_diagonal_le (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) {C : ℝ}
    (hc : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) : ‖diagonal b d‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg x))
  rw [← b.sum_sq_inner_right (diagonal b d x),mul_pow,← b.sum_sq_inner_right x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [diagonal_coord,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hc).mpr (hd i)

theorem entry_ext (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ V)
    {Y Z : V →L[ℝ] E} (h : ∀ i j, ⟪b i,Y (c j)⟫ = ⟪b i,Z (c j)⟫) : Y = Z := by
  have col (j : κ) : Y (c j) = Z (c j) := by
    apply b.repr.injective
    ext i
    change b.repr (Y (c j)) i = b.repr (Z (c j)) i
    simpa only [b.repr_apply_apply] using h i j
  apply ContinuousLinearMap.ext
  intro x
  rw [← c.sum_repr' x,map_sum,map_sum]
  simp only [map_smul,col]

def weight (g h : ℝ) := g / (g+h)

private theorem weight_log_lipschitz {g G h : ℝ} (hg : 0 < g) (hG : g ≤ G) (hh : 0 ≤ h) :
    |weight G h - weight g h| ≤ (Real.log G-Real.log g)/4 := by
  let f := fun x : ℝ => Real.exp x / (Real.exp x+h)
  let d := fun x : ℝ => Real.exp x * h / (Real.exp x+h)^2
  have deriv (x : ℝ) : HasDerivAt f (d x) x := by
    have hd := (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).add_const h)
      (by positivity : Real.exp x+h ≠ 0)
    apply hd.congr_deriv
    change (Real.exp x*(Real.exp x+h)-Real.exp x*Real.exp x)/(Real.exp x+h)^2 =
      Real.exp x*h/(Real.exp x+h)^2
    ring
  have lim (x : ℝ) : ‖d x‖ ≤ (1:ℝ)/4 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [d]; positivity)]
    apply (div_le_iff₀ (by positivity : 0 < (Real.exp x+h)^2)).mpr
    nlinarith only [sq_nonneg (Real.exp x-h)]
  have hGG := hg.trans_le hG
  have hlog := Real.log_le_log hg hG
  have hd := norm_image_sub_le_of_norm_deriv_le_segment' (a := Real.log g) (b := Real.log G)
    (fun x _ => (deriv x).hasDerivWithinAt) (fun x _ => lim x) _ (right_mem_Icc.mpr hlog)
  simpa [f,Real.exp_log hg,Real.exp_log hGG,weight,Real.norm_eq_abs,div_eq_mul_inv,mul_comm]
    using hd

/-- The spectral-spread estimate for the Cauchy symbol, in arbitrary eigenbases. -/
theorem weight_spread {s : ℕ} (b : OrthonormalBasis (Fin (s+1)) ℝ E)
    (c : OrthonormalBasis κ ℝ V) (g : Fin (s+1) → ℝ) (h : κ → ℝ)
    (hg : ∀ i, 0 < g i) (hgmono : Antitone g) (hh : ∀ j, 0 ≤ h j)
    (Y F : V →L[ℝ] E)
    (he : ∀ i j, ⟪b i,Y (c j)⟫ = weight (g i) (h j) * ⟪b i,F (c j)⟫) :
    ‖Y‖ ≤ (1 + Real.log (g 0 / g (Fin.last s))/4)*‖F‖ := by
  classical
  let lo := g (Fin.last s)
  have step (k : Fin (s+1)) : ∃ R : V →L[ℝ] E,
      (∀ i j, ⟪b i,R (c j)⟫ = weight (min (g i) (g k)) (h j) * ⟪b i,F (c j)⟫) ∧
      ‖R‖ ≤ (1+(Real.log (g k)-Real.log lo)/4)*‖F‖ := by
    induction k using Fin.reverseInduction with
    | last =>
      let d := fun j => weight lo (h j)
      have loPos : 0 < lo := hg _
      have hnorm : ‖diagonal c d‖ ≤ 1 := by
        apply norm_diagonal_le c d zero_le_one
        intro j
        have pos : 0 ≤ d j := div_nonneg loPos.le (by linarith [hh j] : 0 ≤ lo+h j)
        rw [abs_of_nonneg pos]
        exact (div_le_one (by linarith [hh j] : 0 < lo+h j)).mpr (by linarith [hh j])
      refine ⟨F.comp (diagonal c d),?_,?_⟩
      · intro i j
        rw [min_eq_right (hgmono (Fin.le_last i))]
        simp [diagonal_basis,real_inner_smul_right,d,lo]
      · simpa [lo] using (F.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg F))
    | cast i ih =>
      obtain ⟨R,hr,hn⟩ := ih
      let d := fun j => weight (g i.castSucc) (h j) - weight (g i.succ) (h j)
      let p := fun l : Fin (s+1) => if l ≤ i.castSucc then (1:ℝ) else 0
      let S := (diagonal b p).comp (F.comp (diagonal c d))
      have gs : g i.succ ≤ g i.castSucc := hgmono (Fin.le_of_lt i.castSucc_lt_succ)
      have ds := (Real.log_le_log (hg _) gs)
      have hp : ‖diagonal b p‖ ≤ 1 := norm_diagonal_le b p zero_le_one (fun l => by simp [p]; split <;> norm_num)
      have hd : ‖diagonal c d‖ ≤ (Real.log (g i.castSucc)-Real.log (g i.succ))/4 :=
        norm_diagonal_le c d (by linarith) (fun j => weight_log_lipschitz (hg _) gs (hh j))
      have hs : ‖S‖ ≤ ((Real.log (g i.castSucc)-Real.log (g i.succ))/4)*‖F‖ := by
        calc ‖S‖ ≤ ‖diagonal b p‖ * ‖F.comp (diagonal c d)‖ := ContinuousLinearMap.opNorm_comp_le _ _
             _ ≤ 1 * (‖F‖ * ((Real.log (g i.castSucc)-Real.log (g i.succ))/4)) := by
               gcongr
               exact (F.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
             _ = _ := by ring
      refine ⟨R+S,?_,?_⟩
      · intro l j
        change ⟪b l,R (c j) + diagonal b p (F (diagonal c d (c j)))⟫ = _
        rw [inner_add_right,hr,diagonal_coord,diagonal_basis,map_smul,real_inner_smul_right]
        by_cases hl : l ≤ i.castSucc
        · rw [min_eq_right (hgmono (hl.trans (Fin.le_of_lt i.castSucc_lt_succ))),
              min_eq_right (hgmono hl)]
          simp [p,hl,d]; ring
        · have hi : i.succ ≤ l := by
            change ¬ l.val ≤ i.val at hl
            change i.val + 1 ≤ l.val
            omega
          rw [min_eq_left (hgmono hi),min_eq_left (hgmono ((Fin.le_of_lt i.castSucc_lt_succ).trans hi))]
          simp [p,hl]
      · exact (norm_add_le _ _).trans (by linarith only [hn,hs])
  obtain ⟨R,hr,hn⟩ := step 0
  have eq : R = Y := entry_ext b c (fun i j => by
    rw [hr,he,min_eq_left (hgmono (Fin.zero_le i))])
  rw [Real.log_div (hg _).ne' (hg _).ne']
  exact eq ▸ hn

theorem sylvester_entries (G : E →L[ℝ] E) (H : V →L[ℝ] V) (hG : G.IsSymmetric)
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ V) (g : ι → ℝ) (h : κ → ℝ)
    (be : ∀ i, G (b i) = g i • b i) (ce : ∀ j, H (c j) = h j • c j)
    (gp : ∀ i, 0 < g i) (hp : ∀ j, 0 ≤ h j)
    (X F : V →L[ℝ] E) (heq : G.comp X + X.comp H = F) (i : ι) (j : κ) :
    ⟪b i,(G.comp X) (c j)⟫ = weight (g i) (h j) * ⟪b i,F (c j)⟫ := by
  have hleft : ⟪b i,G (X (c j))⟫ = g i * ⟪b i,X (c j)⟫ := by
    calc _ = ⟪G (b i),X (c j)⟫ := (hG _ _).symm
         _ = _ := by rw [be,real_inner_smul_left]
  change ⟪b i,G (X (c j))⟫ = _
  rw [← heq]
  change ⟪b i,G (X (c j))⟫ = weight (g i) (h j) * ⟪b i,G (X (c j)) + X (H (c j))⟫
  rw [inner_add_right,hleft,ce,map_smul,real_inner_smul_right]
  unfold weight
  field_simp [ne_of_gt (show 0 < g i+h j by linarith [gp i,hp j])]

/-- The logarithmic condition-number bound in Lemma B.3 for arbitrary positive
definite `G` and positive semidefinite `H`, including repeated eigenvalues. -/
theorem weighted_sylvester_spread {s r : ℕ} (G : Endom (s+1)) (H : Endom r)
    (hG : G.IsPositive) (hGpos : ∀ x ≠ 0, 0 < ⟪x,G x⟫) (hH : H.IsPositive)
    (X F : Space r →L[ℝ] Space (s+1)) (heq : G.comp X + X.comp H = F) :
    let g := hG.toLinearMap.isSymmetric.eigenvalues finrank_euclideanSpace_fin
    ‖G.comp X‖ ≤ (1 + Real.log (g 0 / g (Fin.last s))/4)*‖F‖ := by
  let hs := hG.toLinearMap.isSymmetric
  let ht := hH.toLinearMap.isSymmetric
  let b := hs.eigenvectorBasis finrank_euclideanSpace_fin
  let c := ht.eigenvectorBasis finrank_euclideanSpace_fin
  let g := hs.eigenvalues finrank_euclideanSpace_fin
  let h := ht.eigenvalues finrank_euclideanSpace_fin
  have be i : G (b i) = g i • b i := hs.apply_eigenvectorBasis _ i
  have ce j : H (c j) = h j • c j := ht.apply_eigenvectorBasis _ j
  have gp i : 0 < g i := by
    have hn : b i ≠ 0 := b.orthonormal.ne_zero i
    simpa [be,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
      using hGpos (b i) hn
  have hp j : 0 ≤ h j := by
    simpa [ce,real_inner_smul_right,real_inner_self_eq_norm_sq,c.orthonormal.norm_eq_one]
      using hH.inner_nonneg_right (c j)
  apply weight_spread b c g h gp (hs.eigenvalues_antitone _) hp _ _
  exact sylvester_entries G H hG.isSymmetric b c g h be ce gp hp X F heq

end Paper.Sylvester

