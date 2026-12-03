import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Graph rotation at the Sylvester residual cost, Lemma 7.3. -/
noncomputable section
namespace PaperGeometry
open Set
open scoped InnerProductSpace BigOperators
variable {G E F : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem norm_le_of_eigenvector_bounds (D : G →L[ℝ] G) (hD : D.IsSymmetric)
    (c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ (v : G) (a : ℝ), ‖v‖ = 1 → D v = a • v → |a| ≤ c) : ‖D‖ ≤ c := by
  let b := hD.eigenvectorBasis rfl
  let d := hD.eigenvalues rfl
  have hd i : D (b i) = d i • b i := hD.apply_eigenvectorBasis rfl i
  have ha i : |d i| ≤ c := hbound _ _ (b.orthonormal.norm_eq_one i) (hd i)
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [← b.sum_sq_inner_right (D x), mul_pow, ← b.sum_sq_inner_right x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : ⟪b i,D x⟫_ℝ = d i*⟪b i,x⟫_ℝ := by
    calc
      _ = ⟪D (b i),x⟫_ℝ := (hD _ _).symm
      _ = _ := by rw [hd,real_inner_smul_left]
  rw [he,mul_pow]
  have hd2 : (d i)^2 ≤ c^2 := by
    simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) hc).2 (ha i))
  exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)

private theorem polar_conjugation_bound (A B : G →L[ℝ] G) (U : G ≃ₗᵢ[ℝ] G)
    (hA : A.IsSymmetric)
    (hsym : ∀ x y, ⟪B x,U y⟫_ℝ = ⟪U x,B y⟫_ℝ)
    (hlow : ∀ x, ‖x‖^2 ≤ ⟪B x,U x⟫_ℝ) :
    ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)-A‖ ≤
      ‖A.comp B-B.comp A‖ := by
  let W := U.toContinuousLinearEquiv.toContinuousLinearMap
  let V := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D := V.comp (A.comp W)-A
  let C := A.comp B-B.comp A
  have hD : D.IsSymmetric := by
    apply LinearMap.IsSymmetric.sub _ hA
    intro x y
    change ⟪U.symm (A (U x)),y⟫_ℝ = ⟪x,U.symm (A (U y))⟫_ℝ
    rw [U.symm.inner_map_eq_flip]
    calc
      _ = ⟪U x,A (U y)⟫_ℝ := hA _ _
      _ = _ := U.inner_map_eq_flip _ _
  have hd : ‖D‖ ≤ ‖C‖ := by
    apply norm_le_of_eigenvector_bounds D hD _ (norm_nonneg _)
    intro v a hv he
    have hev : A (U v) = U (a • v) + U (A v) := by
      change U.symm (A (U v))-A v = a • v at he
      simpa using congrArg U (sub_eq_iff_eq_add.mp he)
    have hid : ⟪C v,U v⟫_ℝ = a*⟪B v,U v⟫_ℝ := by
      change ⟪A (B v)-B (A v),U v⟫_ℝ = _
      rw [inner_sub_left,show ⟪A (B v),U v⟫_ℝ = ⟪B v,A (U v)⟫_ℝ from hA _ _,
        hev,inner_add_right,map_smul,real_inner_smul_right,hsym (A v) v,
        real_inner_comm (B v) (U (A v))]
      ring
    have hlo : 1 ≤ ⟪B v,U v⟫_ℝ := by simpa [hv] using hlow v
    calc
      |a| ≤ |a| * ⟪B v,U v⟫_ℝ := le_mul_of_one_le_right (abs_nonneg _) hlo
      _ = |⟪C v,U v⟫_ℝ| := by rw [hid,abs_mul,abs_of_nonneg (zero_le_one.trans hlo)]
      _ ≤ ‖C v‖*‖U v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖C‖ := by simpa [hv] using C.le_opNorm v
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hx : (W.comp (A.comp V)-A) x = -(U (D (U.symm x))) := by
    change U (A (U.symm x))-A x = -U (U.symm (A (U (U.symm x)))-A (U.symm x))
    simp
  rw [show (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)-A) x =
    -(U (D (U.symm x))) from hx, norm_neg, U.norm_map]
  simpa [C] using (D.le_opNorm (U.symm x)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

private theorem polar_from_orthogonal_columns {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ G) (B : G →L[ℝ] G) (hor : Pairwise fun i j => ⟪B (b i),B (b j)⟫_ℝ = 0)
    (hb : ∀ i, 1 ≤ ‖B (b i)‖) :
    ∃ U : G ≃ₗᵢ[ℝ] G, (∀ i, B (b i) = ‖B (b i)‖ • U (b i)) ∧
      (∀ x y, ⟪B x,U y⟫_ℝ = ⟪U x,B y⟫_ℝ) ∧ (∀ x, ‖x‖^2 ≤ ⟪B x,U x⟫_ℝ) := by
  classical
  let v i := NormedSpace.normalize (B (b i))
  have hv : Orthonormal ℝ v := by
    constructor
    · intro i; exact NormedSpace.norm_normalize (norm_pos_iff.mp (zero_lt_one.trans_le (hb i)))
    · intro i j hij
      simp [v,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right,hor hij]
  have htop := hv.linearIndependent.span_eq_top_of_card_eq_finrank'
    (Module.finrank_eq_card_basis b.toBasis).symm
  let o := OrthonormalBasis.mk hv htop.ge
  let U := b.equiv o (Equiv.refl ι)
  have col i : B (b i) = ‖B (b i)‖ • U (b i) := by
    simp [U,o,v]
  let c (x : G) (i : ι) := ⟪b i,x⟫_ℝ
  have bil (x y : G) : ⟪B x,U y⟫_ℝ = ∑ i, c x i * (‖B (b i)‖ * c y i) := by
    rw [show ⟪B x,U y⟫_ℝ = ⟪B (∑ i, c x i • b i),U y⟫_ℝ from
      congrArg (fun z => ⟪B z,U y⟫_ℝ) (b.sum_repr' x).symm]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
    apply Finset.sum_congr rfl
    intro i _
    nth_rw 1 [col i]
    rw [real_inner_smul_left,U.inner_map_map]
  refine ⟨U,col,?_,?_⟩
  · intro x y
    rw [real_inner_comm (B y) (U x),bil,bil]
    apply Finset.sum_congr rfl; intro i _; ring
  · intro x
    rw [bil, ← b.sum_sq_inner_right x]
    apply Finset.sum_le_sum; intro i _
    change (c x i)^2 ≤ c x i*(‖B (b i)‖*c x i)
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hb i)) (sq_nonneg (c x i))]

abbrev HilbertPair (E F : Type*) := WithLp 2 (E × F)

/-- Place a pair of operators on the diagonal of a Hilbert direct sum. -/
def blockDiagonal (H : E →L[ℝ] E) (L : F →L[ℝ] F) : HilbertPair E F →L[ℝ] HilbertPair E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    ((H.prodMap L).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap)

private def graphBlock (X : E →L[ℝ] F) : HilbertPair E F →L[ℝ] HilbertPair E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    (((WithLp.fstL 2 ℝ E F) - X.adjoint.comp (WithLp.sndL 2 ℝ E F)).prod
      (X.comp (WithLp.fstL 2 ℝ E F) + WithLp.sndL 2 ℝ E F))

private theorem graphBlock_apply (X : E →L[ℝ] F) (z : HilbertPair E F) :
    graphBlock X z = WithLp.toLp 2 (z.fst - X.adjoint z.snd, X z.fst + z.snd) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem block_symm (H : E →L[ℝ] E) (L : F →L[ℝ] F) (hH : H.IsSymmetric)
    (hL : L.IsSymmetric) : (blockDiagonal H L).IsSymmetric := by
  intro x y
  change ⟪H x.fst,y.fst⟫_ℝ + ⟪L x.snd,y.snd⟫_ℝ =
    ⟪x.fst,H y.fst⟫_ℝ + ⟪x.snd,L y.snd⟫_ℝ
  exact congrArg₂ (·+·) (hH ..) (hL ..)

private theorem graph_commutator (H : E →L[ℝ] E) (L : F →L[ℝ] F) (X : E →L[ℝ] F)
    (hH : H.IsSymmetric) (hL : L.IsSymmetric) :
    ‖(blockDiagonal H L).comp (graphBlock X)-(graphBlock X).comp (blockDiagonal H L)‖ ≤
      ‖X.comp H-L.comp X‖ := by
  let Y := X.comp H-L.comp X
  let D := (blockDiagonal H L).comp (graphBlock X)-(graphBlock X).comp (blockDiagonal H L)
  have hY (y : F) : Y.adjoint y = H (X.adjoint y)-X.adjoint (L y) := by
    apply ext_inner_right ℝ
    intro x
    rw [Y.adjoint_inner_left]
    change ⟪y,X (H x)-L (X x)⟫_ℝ = _
    rw [inner_sub_right,inner_sub_left,← X.adjoint_inner_left]
    exact congrArg₂ (·-·) (hH _ _).symm (by rw [X.adjoint_inner_left]; exact (hL _ _).symm)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have hf : (D z).fst = -Y.adjoint z.snd := by
    change H (z.fst-X.adjoint z.snd) - (H z.fst-X.adjoint (L z.snd)) = _
    rw [hY,map_sub]; abel
  have hs : (D z).snd = -Y z.fst := by
    change L (X z.fst+z.snd)-(X (H z.fst)+L z.snd) = -(X (H z.fst)-L (X z.fst))
    rw [map_add]; abel
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖D z‖^2 ≤ (‖Y‖*‖z‖)^2
  rw [WithLp.prod_norm_sq_eq_of_L2, hf, hs, norm_neg, norm_neg,mul_pow,
    WithLp.prod_norm_sq_eq_of_L2,mul_add]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (Y.adjoint.le_opNorm z.snd) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (Y.le_opNorm z.fst) 2
  simp only [mul_pow,ContinuousLinearMap.adjoint.norm_map] at h₁ h₂
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem range_eq_of_columns {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (L M : E →L[ℝ] F) (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (he : ∀ i, M (b i) = d i • L (b i)) : Set.range L = Set.range M := by
  have incl (V W : E →L[ℝ] F) (h : ∀ i, V (b i) ∈ LinearMap.range W.toLinearMap) :
      Set.range V ⊆ Set.range W := by
    rintro _ ⟨x,rfl⟩
    change V x ∈ LinearMap.range W.toLinearMap
    rw [← b.sum_repr' x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (h i)
  apply Set.Subset.antisymm (incl L M ?_) (incl M L ?_)
  · intro i
    refine ⟨(d i)⁻¹ • b i, ?_⟩
    change M ((d i)⁻¹ • b i) = _
    simp [he,map_smul,smul_smul, hd i]
  · intro i
    refine ⟨d i • b i, ?_⟩
    change L (d i • b i) = M (b i)
    simpa only [map_smul] using (he i).symm

private def firstInclusion : E →L[ℝ] HilbertPair E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E F)

/-- The orthogonal rotation carries the entire first summand onto the graph of
`X`. The perturbation is controlled in the Hilbert-space operator norm. -/
theorem graph_realization (H : E →L[ℝ] E) (L : F →L[ℝ] F) (X : E →L[ℝ] F)
    (hH : H.IsSymmetric) (hL : L.IsSymmetric) :
    ∃ U : HilbertPair E F ≃ₗᵢ[ℝ] HilbertPair E F,
      Set.range (fun x : E => U (WithLp.toLp 2 (x,(0:F)))) =
        Set.range (fun x : E => WithLp.toLp 2 (x,X x)) ∧
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((blockDiagonal H L).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)-
        blockDiagonal H L‖ ≤ ‖X.comp H-L.comp X‖ := by
  classical
  let B := graphBlock X
  let h₁ := X.isPositive_adjoint_comp_self.toLinearMap.isSymmetric
  let h₂ := X.isPositive_self_comp_adjoint.toLinearMap.isSymmetric
  let v := h₁.eigenvectorBasis rfl
  let w := h₂.eigenvectorBasis rfl
  let b := v.prod w
  have i₁ i : B (b (Sum.inl i)) = WithLp.toLp 2 (v i,X (v i)) := by
    simp [B,b,OrthonormalBasis.prod_apply,graphBlock_apply]
  have i₂ i : B (b (Sum.inr i)) = WithLp.toLp 2 (-X.adjoint (w i),w i) := by
    simp [B,b,OrthonormalBasis.prod_apply,graphBlock_apply]
  have horth : Pairwise fun i j => ⟪B (b i),B (b j)⟫_ℝ = 0 := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hn : i ≠ j := by simpa using hij
        have h := v.orthonormal.2 hn
        rw [i₁,i₁]
        change ⟪v i,v j⟫_ℝ + ⟪X (v i),X (v j)⟫_ℝ = 0
        have hd : X.adjoint (X (v i)) = h₁.eigenvalues rfl i • v i := h₁.apply_eigenvectorBasis rfl i
        rw [← X.adjoint_inner_left,hd,real_inner_smul_left,h]; ring
      | inr j =>
        rw [i₁,i₂]
        change ⟪v i,-X.adjoint (w j)⟫_ℝ + ⟪X (v i),w j⟫_ℝ = 0
        rw [inner_neg_right,X.adjoint_inner_right]; ring
    | inr i =>
      cases j with
      | inl j =>
        rw [i₂,i₁]
        change ⟪-X.adjoint (w i),v j⟫_ℝ + ⟪w i,X (v j)⟫_ℝ = 0
        rw [inner_neg_left,X.adjoint_inner_left]; ring
      | inr j =>
        have hn : i ≠ j := by simpa using hij
        have h := w.orthonormal.2 hn
        rw [i₂,i₂]
        change ⟪-X.adjoint (w i),-X.adjoint (w j)⟫_ℝ + ⟪w i,w j⟫_ℝ = 0
        have hd : X (X.adjoint (w i)) = h₂.eigenvalues rfl i • w i := h₂.apply_eigenvectorBasis rfl i
        rw [inner_neg_left,inner_neg_right,neg_neg,X.adjoint_inner_right,hd,real_inner_smul_left,h]; ring
  have hnorm i : 1 ≤ ‖B (b i)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    cases i with
    | inl i =>
      rw [i₁,WithLp.prod_norm_sq_eq_of_L2]
      change 1^2 ≤ ‖v i‖^2+‖X (v i)‖^2
      rw [v.orthonormal.norm_eq_one]
      linarith [sq_nonneg ‖X (v i)‖]
    | inr i =>
      rw [i₂,WithLp.prod_norm_sq_eq_of_L2]
      change 1^2 ≤ ‖-X.adjoint (w i)‖^2+‖w i‖^2
      rw [w.orthonormal.norm_eq_one]
      linarith [sq_nonneg ‖-X.adjoint (w i)‖]
  obtain ⟨U,hcol,hsym,hlow⟩ := polar_from_orthogonal_columns b B horth hnorm
  refine ⟨U,?_,(polar_conjugation_bound _ _ _ (block_symm H L hH hL) hsym hlow).trans
    (graph_commutator H L X hH hL)⟩
  let V := U.toContinuousLinearEquiv.toContinuousLinearMap.comp (firstInclusion (E := E) (F := F))
  let M := B.comp (firstInclusion (E := E) (F := F))
  have he i : M (v i) = ‖B (b (Sum.inl i))‖ • V (v i) := by
    simpa [b,OrthonormalBasis.prod_apply,V,M,firstInclusion] using hcol (Sum.inl i)
  have hr := range_eq_of_columns v V M (fun i => ‖B (b (Sum.inl i))‖)
    (fun i => (zero_lt_one.trans_le (hnorm (Sum.inl i))).ne') he
  change Set.range V = _
  rw [hr]
  apply congrArg Set.range
  funext x
  change B (WithLp.toLp 2 (x,(0:F))) = _
  simp [B,graphBlock_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An arbitrary additional orthogonal block is fixed pointwise, without
increasing the perturbation norm. Apply this to the isometry in `graph_realization`. -/
theorem rotation_fixed_summand (U : E ≃ₗᵢ[ℝ] E) (A : E →L[ℝ] E) (K : F →L[ℝ] F) :
    ∃ W : HilbertPair E F ≃ₗᵢ[ℝ] HilbertPair E F,
      (∀ x y, W (WithLp.toLp 2 (x,y)) = WithLp.toLp 2 (U x,y)) ∧
      ‖W.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((blockDiagonal A K).comp W.symm.toContinuousLinearEquiv.toContinuousLinearMap)-
        blockDiagonal A K‖ ≤ ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)-A‖ := by
  let W := U.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ F)
  let D := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)-A
  let D' := W.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((blockDiagonal A K).comp W.symm.toContinuousLinearEquiv.toContinuousLinearMap)-
      blockDiagonal A K
  refine ⟨W,fun _ _ => rfl,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖D' z‖ ≤ ‖D‖*‖z‖
  have h : ‖D' z‖ = ‖D z.fst‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖D z.fst‖^2+‖K z.snd-K z.snd‖^2 = _
    simp
  rw [h]
  have hfst : ‖z.fst‖ ≤ ‖z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2 z]
    linarith [sq_nonneg ‖z.snd‖]
  exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hfst (norm_nonneg _))

end PaperGeometry
