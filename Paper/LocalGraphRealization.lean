import Paper.LocalGraphFrame

/-! Converse and two state-set inclusions in the local graph lemma. -/
noncomputable section
namespace Paper.LocalGraph
open Set PaperGeometry ScalarPrice
open scoped RealInnerProductSpace Pointwise
variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

private theorem diag_sym {I : Type*} [Fintype I] (d : I → ℝ) : (coordDiag d).IsSymmetric := by
  let b := EuclideanSpace.basisFun I ℝ
  intro x y
  change ⟪coordDiag d x,y⟫=⟪x,coordDiag d y⟫
  rw [←b.sum_inner_mul_inner (coordDiag d x) y,←b.sum_inner_mul_inner x (coordDiag d y)]
  apply Finset.sum_congr rfl; intro i _
  rw [real_inner_comm (b i) (coordDiag d x),Sylvester.diagonal_coord,Sylvester.diagonal_coord,
    real_inner_comm (b i) x]; ring

set_option maxRecDepth 2048 in
/-- One admissible covariance realizes the whole graph at the Sylvester residual cost. -/
theorem realize_graph (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : ι ⊕ κ ≃ Fin n) (hi : ∀ i,idx (.inl i) ≤ k) (hj : ∀ j,k < idx (.inr j))
    (X : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) {δ : ℝ}
    (hres : ‖residual (coordDiag (fun i : ι => a (idx (.inl i))))
      (coordDiag (fun i : κ => a (idx (.inr i)))) X‖≤δ) :
    ∃ C : Endom n, C.IsPositive ∧ ‖C-A‖≤δ ∧ ∃ w, OrderedFrame C w a ∧
      frameSplit hf.1 idx '' (leadingSpan w k : Set (Space n))=range (graphVector X) := by
  let e := frameSplit hf.1 idx
  let H := coordDiag (fun i : ι => a (idx (.inl i)))
  let L := coordDiag (fun i : κ => a (idx (.inr i)))
  let B := blockDiagonal H L
  have diag (y) : e (A y)=B (e y) := frameSplit_diagonal hf idx y
  obtain ⟨U,hrange,hcost⟩ := graph_realization H L X (diag_sym _) (diag_sym _)
  let V := (e.trans U).trans e.symm
  let C := V.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hC : C.IsPositive := (ContinuousLinearMap.isPositive_toLinearMap_iff C).mp
    ((LinearMap.isPositive_linearIsometryEquiv_conj_iff V).mpr hA.toLinearMap)
  let D := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)-B
  have close : ‖C-A‖≤δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hres)
    intro y
    have eq : e ((C-A) y)=D (e y) := by
      change e (V (A (V.symm y))-A y)=U (B (U.symm (e y)))-B (e y)
      rw [map_sub,diag]; simp [V,diag]
    calc ‖(C-A) y‖ = ‖D (e y)‖ := by rw [←eq,e.norm_map]
         _ ≤ ‖D‖*‖e y‖ := D.le_opNorm _
         _ ≤ δ*‖y‖ := by rw [e.norm_map]; exact mul_le_mul_of_nonneg_right (hcost.trans hres) (norm_nonneg _)
  let w := fun i => V (v i)
  have hw : OrderedFrame C w a := by
    refine ⟨(V.toLinearIsometry.orthonormal_comp_iff).mpr hf.1,hf.2.1,fun i => ?_⟩
    change V (A (V.symm (V (v i))))=_
    rw [V.symm_apply_apply,hf.2.2,map_smul]
  have im : (leadingSpan w k : Set (Space n))=V '' (leadingSpan v k : Set (Space n)) := by
    ext x
    obtain ⟨y,rfl⟩ := V.surjective x
    rw [V.injective.mem_set_image]
    change V y∈leadingSpan w k ↔ y∈leadingSpan v k
    rw [mem_leadingSpan_iff hw.1,mem_leadingSpan_iff hf.1]
    simp [w,V.inner_map_map]
  refine ⟨C,hC,close,w,hw,?_⟩
  rw [im,←head_range hf.1 k idx hi hj,←range_comp,←range_comp]
  change range _=range (fun x => WithLp.toLp 2 (x,X x))
  rw [←hrange]; apply congrArg range; funext x
  change e (V (e.symm _))=U _
  simp [V]

/-- The paper's Z(u), the evaluation at u of the Sylvester residual unit ball. -/
def directions {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (H : E →L[ℝ] E) (L : F →L[ℝ] F) (u : E) : Set F :=
  {z | ∃ X : E →L[ℝ] F, ‖residual H L X‖≤1 ∧ X u=z}

theorem direction_norm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (H : E →L[ℝ] E) (L : F →L[ℝ] F) {a b : ℝ} (hg : b<a)
    (hh : ∀ v,a*‖v‖^2≤⟪H v,v⟫) (hl : ∀ w,⟪L w,w⟫≤b*‖w‖^2)
    {u : E} {z : F} (hz : z∈directions H L u) : ‖z‖≤‖u‖/(a-b) := by
  obtain ⟨X,hX,rfl⟩ := hz
  apply (le_div_iff₀ (sub_pos.mpr hg)).mpr
  have hn := (sylvester_gap H L X hh hl).trans hX
  calc ‖X u‖*(a-b) ≤ (‖X‖*‖u‖)*(a-b) := mul_le_mul_of_nonneg_right (X.le_opNorm u) (sub_nonneg.mpr hg.le)
       _ = ((a-b)*‖X‖)*‖u‖ := by ring
       _ ≤ ‖u‖ := by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg u)

private theorem residual_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (H : E →L[ℝ] E) (L : F →L[ℝ] F) (X : E →L[ℝ] F) (t : ℝ) :
    residual H L (t • X)=t • residual H L X := by ext y; simp [residual,smul_sub]

/-- The two state inclusions, directly on the paper's covariance class. -/
theorem state_inclusions (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k j : Fin n) (idx : ι ⊕ κ ≃ Fin n)
    (hi : ∀ i,idx (.inl i) ≤ k) (hj : ∀ i,j ≤ idx (.inr i)) (hkj : k<j)
    {δ M : ℝ} (hδ : 0<δ) (hg : 2*δ<a k-a j)
    (u : EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ κ)
    (hn : ‖WithLp.toLp 2 (u,δ • z)‖≤M) :
    let H := coordDiag (fun i : ι => a (idx (.inl i)))
    let L := coordDiag (fun i : κ => a (idx (.inr i)))
    let y := (frameSplit hf.1 idx).symm (WithLp.toLp 2 (u,δ • z))
    (z∈directions H L u → y∈covarianceClass A k δ M) ∧
      (y∈covarianceClass A k δ M → z∈factor δ (a k-a j) • directions H L u) := by
  dsimp only
  let H := coordDiag (fun i : ι => a (idx (.inl i)))
  let L := coordDiag (fun i : κ => a (idx (.inr i)))
  let e := frameSplit hf.1 idx
  let y := e.symm (WithLp.toLp 2 (u,δ • z))
  let b := factor δ (a k-a j)
  have hb : 0 < b := div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))
  constructor
  · rintro ⟨X,hX,rfl⟩
    apply covariance_graph_ball hA k e H L (frameSplit_diagonal hf idx)
      (frameSplit_head_witness hA hf k idx (fun i => hf.2.1 (hi i))) (δ • X) _ u hn
    change ‖residual H L (δ • X)‖≤δ
    rw [residual_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    simpa using mul_le_mul_of_nonneg_left hX hδ.le
  · rintro ⟨_,C,hC,hd,w,c,hw,orth⟩
    obtain ⟨_,X,hr,_,hX⟩ := admissible_graph hf hw hC k j idx hi hj hkj hδ hg hd
    have hm : e y∈range (graphVector X) :=
      hr ▸ (mem_image_of_mem e ((mem_leadingSpan_iff hw.1 k y).mpr orth))
    obtain ⟨v',hv'⟩ := hm
    change graphVector X v'=e (e.symm _) at hv'
    rw [e.apply_symm_apply] at hv'
    have eu : v'=u := congrArg WithLp.fst hv'
    subst v'
    have ez : X u=δ • z := congrArg WithLp.snd hv'
    refine ⟨b⁻¹ • z,⟨(b*δ)⁻¹ • X,?_,?_⟩,?_⟩
    · rw [residual_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mul_pos hb hδ))]
      exact (inv_mul_le_one₀ (mul_pos hb hδ)).mpr hX
    · change (b*δ)⁻¹ • X u=b⁻¹ • z
      rw [ez,smul_smul]; congr 1; field_simp
    · change b • (b⁻¹ • z)=z; rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]

end Paper.LocalGraph
