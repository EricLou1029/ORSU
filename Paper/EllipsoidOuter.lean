import Paper.EllipsoidInner
import Paper.SylvesterDimension
import Paper.RecoveryTransfer
import Mathlib.Data.Finset.Sort

/-! The spectral-deficit bound and the outer inclusion in Theorem 3.1. -/
noncomputable section
namespace Paper
open Set ScalarPrice Sylvester
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

/-- Strictly deep nominal eigenvalues used in the ellipsoid constant. -/
def ellipsoidDeep (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i < a k-δ)

/-- The constant B_* in Theorem 3.1 (including the empty deep eigenspace). -/
def ellipsoidBeta (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) : ℝ :=
  1+beta (min (ellipsoidDeep a k δ).card (k.val+1))

theorem ellipsoidBeta_pos (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) : 0 < ellipsoidBeta a k δ := by
  unfold ellipsoidBeta
  linarith [beta_nonneg (min (ellipsoidDeep a k δ).card (k.val+1))]

def spreadCoefficient : {s : ℕ} → (Fin s → ℝ) → ℝ
  | 0, _ => 0
  | s+1, g => 1+Real.log (g 0 / g (Fin.last s))/4

private theorem spread_nonneg {s : ℕ} (u : Fin s → ℝ) (up : ∀ i, 0<u i) (um : Antitone u) :
    0≤spreadCoefficient u := by
  cases s with
  | zero => exact le_rfl
  | succ s =>
    have lb := Real.log_nonneg ((one_le_div (up (Fin.last s))).mpr (um (Fin.zero_le _)))
    change 0≤1+Real.log (u 0/u (Fin.last s))/4
    linarith

/-- The positive deficits on the strict deep eigenspace, in decreasing order. -/
def deepDeficits (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) :
    Fin (ellipsoidDeep a k δ).card → ℝ := fun i =>
  a k-δ-a (((ellipsoidDeep a k δ).orderIsoOfFin rfl i.rev).val)

/-- The minimum of the dimension and logarithmic spectral bounds in Appendix B. -/
def refinedBeta (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) :=
  1+min (beta (min (ellipsoidDeep a k δ).card (k.val+1))) (spreadCoefficient (deepDeficits a k δ))

theorem refinedBeta_le (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) : refinedBeta a k δ ≤ ellipsoidBeta a k δ :=
  add_le_add_right (min_le_left ..) 1

theorem refinedBeta_empty (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) (empty : (ellipsoidDeep a k δ).card=0) :
    refinedBeta a k δ=1 := by
  have sp {s : ℕ} (g : Fin s → ℝ) (h : s=0) : spreadCoefficient g=0 := by subst s; rfl
  simp [refinedBeta,sp _ empty,empty,beta]

theorem deepDeficits_positive (a : Fin n → ℝ) (k : Fin n) (δ : ℝ)
    (i : Fin (ellipsoidDeep a k δ).card) : 0<deepDeficits a k δ i :=
  sub_pos.mpr ((Finset.mem_filter.mp (((ellipsoidDeep a k δ).orderIsoOfFin rfl i.rev).property)).2)

theorem deepDeficits_antitone (hf : OrderedFrame A v a) (k : Fin n) (δ : ℝ) : Antitone (deepDeficits a k δ) :=
  fun _ _ hij => sub_le_sub_left (hf.2.1 (((ellipsoidDeep a k δ).orderIsoOfFin rfl).monotone
    (Fin.rev_le_rev.mpr hij))) _

/-- A uniform positive deficit ratio supplies a comparison independent of the ambient dimension. -/
theorem refinedBeta_le_log_ratio (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) {R : ℝ} (hr : 1≤R)
    (ratio : ∀ i j, deepDeficits a k δ i / deepDeficits a k δ j ≤ R) :
    refinedBeta a k δ≤2+Real.log R/4 := by
  have cap {s : ℕ} (g : Fin s → ℝ) (hp : ∀ i, 0<g i) (rat : ∀ i j, g i/g j≤R) :
      spreadCoefficient g ≤ 1+Real.log R/4 := by
    cases s with
    | zero => change 0≤1+Real.log R/4; linarith [Real.log_nonneg hr]
    | succ s =>
      change 1+Real.log (g 0/g (Fin.last s))/4≤1+Real.log R/4
      exact add_le_add_right (div_le_div_of_nonneg_right (Real.log_le_log
        (div_pos (hp _) (hp _)) (rat _ _)) (by norm_num)) _
  unfold refinedBeta
  linarith only [min_le_right (beta (min (ellipsoidDeep a k δ).card (k.val+1))) (spreadCoefficient (deepDeficits a k δ)),
    cap _ (deepDeficits_positive a k δ) ratio]

theorem refinedBeta_pos (hf : OrderedFrame A v a) (k : Fin n) (δ : ℝ) : 0<refinedBeta a k δ := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (le_min (beta_nonneg _) (spread_nonneg _
    (deepDeficits_positive _ _ _) (deepDeficits_antitone hf _ _)))

private theorem row_spread {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {s r : ℕ}
    (b : OrthonormalBasis (Fin s) ℝ E) (c : OrthonormalBasis (Fin r) ℝ V)
    (g : Fin s → ℝ) (h : Fin r → ℝ) (gp : ∀ i, 0<g i) (hp : ∀ j, 0≤h j)
    (gm : Antitone g) (hm : Antitone h) (Y F : V →L[ℝ] E)
    (he : ∀ i j, ⟪b i,Y (c j)⟫=weight (g i) (h j)*⟪b i,F (c j)⟫) :
    ‖Y‖ ≤ spreadCoefficient g*‖F‖ := by
  cases s with
  | zero => simpa [spreadCoefficient,beta] using weight_dimension b c g h gp hp gm hm Y F he
  | succ s => exact weight_spread b c g h gp gm hp Y F he

/-- Spectral deficit on a state in the union of all admissible leading spaces.
Use the minimum of the dimension coefficient and the positive deficit spread. -/
theorem covariance_spectralDeficit_refined (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hδ : 0 ≤ δ) {x : Space n} (hx : x ∈ covarianceClass A k δ M) :
    ‖spectralDeficit v a k x‖ ≤ refinedBeta a k δ * δ * ‖x‖ := by
  classical
  obtain ⟨_,C,hCp,dist,w,c,hC,htail⟩ := hx
  let α := a k-δ
  let J := ellipsoidDeep a k δ
  let I := Finset.Iic k
  let V := Submodule.span ℝ ((J.image v : Finset (Space n)) : Set (Space n))
  let U := Submodule.span ℝ ((I.image w : Finset (Space n)) : Set (Space n))
  let e := J.orderIsoOfFin rfl
  let f := I.orderIsoOfFin rfl
  let idx := fun (i : Fin J.card) => (e i.rev).val
  let col := fun (j : Fin I.card) => (f j).val
  let b : OrthonormalBasis (Fin J.card) ℝ V :=
    (OrthonormalBasis.span hf.1 J).reindex (e.toEquiv.symm.trans Fin.revPerm)
  let d : OrthonormalBasis (Fin I.card) ℝ U := (OrthonormalBasis.span hC.1 I).reindex f.toEquiv.symm
  have bi (i) : (b i : Space n) = v (idx i) := by
    simp [b,idx,OrthonormalBasis.reindex_apply,Fin.revPerm_symm]
  have dj (j) : (d j : Space n) = w (col j) := by
    simp [d,col,OrthonormalBasis.reindex_apply]
  let g := fun i => α-a (idx i)
  let h := fun j => c (col j)-α
  have gp i : 0 < g i := by
    exact sub_pos.mpr ((Finset.mem_filter.mp (e i.rev).property).2)
  have cut : α ≤ c k := by
    have hw := orderedFrame_weyl hf hC k
    rw [norm_sub_rev A C] at hw
    dsimp [α]
    linarith only [le_abs_self (a k-c k),hw,dist]
  have hp j : 0 ≤ h j := sub_nonneg.mpr (cut.trans (hC.2.1 (Finset.mem_Iic.mp (f j).property)))
  have gm : Antitone g := by
    intro i j hij
    apply sub_le_sub_left
    apply hf.2.1
    exact e.monotone (Fin.rev_le_rev.mpr hij)
  have hm : Antitone h := fun i j hij => sub_le_sub_right (hC.2.1 (f.monotone hij)) _
  let B := frameBasis hf.1
  let deep := fun i => max (α-a i) 0
  let D' := diagonal B deep
  let D := spectralDeficit v a k
  let Y := V.orthogonalProjectionOnto.comp (D'.comp U.subtypeL)
  let F := V.orthogonalProjectionOnto.comp ((C-A).comp U.subtypeL)
  have Fentry (i j) : ⟪b i,F (d j)⟫ = (c (col j)-a (idx i)) * ⟪v (idx i),w (col j)⟫ := by
    change ⟪b i,V.orthogonalProjectionOnto ((C-A) (d j : Space n))⟫ = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,bi,dj,sub_apply,inner_sub_right,
      hC.2.2,real_inner_smul_right,← hA.inner_left_eq_inner_right,hf.2.2,real_inner_smul_left]
    ring
  have Yentry i j : ⟪b i,Y (d j)⟫ = g i * ⟪v (idx i),w (col j)⟫ := by
    change ⟪b i,V.orthogonalProjectionOnto (D' (d j : Space n))⟫ = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,bi,dj]
    change ⟪v (idx i),diagonal B deep (w (col j))⟫ = _
    rw [← frameBasis_apply hf.1 (idx i),diagonal_coord]
    simp only [frameBasis_apply]
    rw [show deep (idx i) = g i from max_eq_left (gp i).le]
  have entries i j : ⟪b i,Y (d j)⟫ = weight (g i) (h j)*⟪b i,F (d j)⟫ := by
    rw [Yentry,Fentry]
    have sum : g i+h j = c (col j)-a (idx i) := by dsimp [g,h]; ring
    unfold weight
    rw [← sum, ← mul_assoc,div_mul_cancel₀ _ (ne_of_gt (add_pos_of_pos_of_nonneg (gp i) (hp j)))]
  let Q := min (beta (min J.card I.card)) (spreadCoefficient g)
  have yn : ‖Y‖ ≤ Q*‖F‖ := by
    rw [show Q*‖F‖=min (beta (min J.card I.card)*‖F‖) (spreadCoefficient g*‖F‖) from
      min_mul_of_nonneg _ _ (norm_nonneg F)]
    exact le_min (weight_dimension b d g h gp hp gm hm Y F entries) (row_spread b d g h gp hp gm hm Y F entries)
  have nn : 0≤Q := le_min (beta_nonneg _) (spread_nonneg g gp gm)
  have fn : ‖F‖ ≤ δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hδ
    intro z
    calc ‖F z‖ ≤ ‖(C-A) (z : Space n)‖ := V.norm_orthogonalProjectionOnto_apply_le _
         _ ≤ ‖C-A‖*‖(z : Space n)‖ := (C-A).le_opNorm _
         _ ≤ _ := mul_le_mul_of_nonneg_right dist (norm_nonneg z)
  have hxU : x ∈ U := by
    simpa [U,I,leadingSpan,Finset.coe_image] using (mem_leadingSpan_iff hC.1 k x).mpr htail
  have dxV : D' x ∈ V := by
    change (∑ i, deep i • InnerProductSpace.rankOne ℝ (B i) (B i)) x ∈ V
    rw [sum_apply]
    apply V.sum_mem
    intro i _
    by_cases hi : i ∈ J
    · have mem : v i ∈ V := Submodule.subset_span (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
      simp only [smul_apply,InnerProductSpace.rankOne_apply]
      exact V.smul_mem _ (V.smul_mem _ (by simpa [B] using mem))
    · have ha : α ≤ a i := by simpa [J,ellipsoidDeep,α] using hi
      simp [deep,max_eq_right (sub_nonpos.mpr ha)]
  have xbound : ‖D' x‖ ≤ Q*δ*‖x‖ := by
    let z : U := ⟨x,hxU⟩
    have eqn : ‖Y z‖ = ‖D' x‖ := V.norm_orthogonalProjectionOnto_apply dxV
    rw [← eqn]
    exact (Y.le_opNorm z).trans (mul_le_mul_of_nonneg_right (yn.trans
      (mul_le_mul_of_nonneg_left fn nn)) (norm_nonneg _))
  let shift := fun i => max (a k-a i) 0 - deep i
  have sd : D-D' = diagonal B shift := by
    apply entry_ext B B
    intro i j
    have hh : (D-D') (B j) = diagonal B shift (B j) := by
      simp only [D,D',B,sub_apply,frameBasis_apply,spectralDeficit_eigen hf.1]
      change max (a k-a j) 0 • v j - diagonal (frameBasis hf.1) deep (v j) = _
      rw [← frameBasis_apply hf.1 j,diagonal_basis,← sub_smul,diagonal_basis]
    rw [hh]
  have shiftN : ‖D-D'‖ ≤ δ := by
    rw [sd]
    apply norm_diagonal_le B shift hδ
    intro i
    dsimp [shift,deep,α]
    rw [abs_le]
    grind
  have tri : ‖D x‖ ≤ ‖(D-D') x‖+‖D' x‖ := by
    simpa using norm_add_le ((D-D') x) (D' x)
  have diff := ((D-D').le_opNorm x).trans (mul_le_mul_of_nonneg_right shiftN (norm_nonneg x))
  have count : I.card = k.val+1 := Fin.card_Iic k
  change ‖D x‖ ≤ (1+min (beta (min J.card (k.val+1))) (spreadCoefficient g))*δ*‖x‖
  rw [← count]
  change ‖D x‖ ≤ (1+Q)*δ*‖x‖
  linarith only [tri,diff,xbound]

theorem covariance_spectralDeficit_bound (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hδ : 0 ≤ δ) {x : Space n} (hx : x ∈ covarianceClass A k δ M) :
    ‖spectralDeficit v a k x‖ ≤ ellipsoidBeta a k δ * δ * ‖x‖ := by
  apply (covariance_spectralDeficit_refined hA hf k hδ hx).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (refinedBeta_le _ _ _) hδ) (norm_nonneg _)

private theorem mem_ellipsoid_of_bounds {D : Endom n} {x : Space n} {δ M B : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hB : 0 < B) (normx : ‖x‖ ≤ M) (bn : ‖D x‖ ≤ B*δ*M) :
    x ∈ recoveryEllipsoid D B δ M := by
  have sd := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ B*δ*M)).mpr bn
  have sx := (sq_le_sq₀ (norm_nonneg _) hM).mpr normx
  change ‖x‖^2 + ‖D x‖^2 / (Real.sqrt 3*B*δ^2) ≤ M^2*(1+B/Real.sqrt 3)
  have hs : 0 < Real.sqrt 3 := by positivity
  have e : (B*δ*M)^2 / (Real.sqrt 3*B*δ^2) = M^2*(B/Real.sqrt 3) := by field_simp
  calc _ ≤ M^2+(B*δ*M)^2/(Real.sqrt 3*B*δ^2) := by gcongr
       _ = _ := by rw [e]; ring

/-- The outer inclusion in Theorem 3.1 with its explicit model-dependent constant. -/
theorem recoveryEllipsoid_outer (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    covarianceClass A k δ M ⊆ recoveryEllipsoid (spectralDeficit v a k) (ellipsoidBeta a k δ) δ M := by
  intro x hx
  have hB := ellipsoidBeta_pos a k δ
  exact mem_ellipsoid_of_bounds hδ hM hB hx.1 ((covariance_spectralDeficit_bound hA hf k hδ.le hx).trans
    (mul_le_mul_of_nonneg_left hx.1 (mul_nonneg hB.le hδ.le)))

/-- The same ellipsoid bounds the complete half-difference set. -/
theorem recoveryEllipsoid_halfDiff_outer (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    halfDiff (covarianceClass A k δ M) ⊆
      recoveryEllipsoid (spectralDeficit v a k) (ellipsoidBeta a k δ) δ M := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  let D := spectralDeficit v a k
  let B := ellipsoidBeta a k δ
  have hB : 0 < B := ellipsoidBeta_pos _ _ _
  have bound (z : Space n) (hz : z ∈ covarianceClass A k δ M) : ‖D z‖ ≤ B*δ*M :=
    (covariance_spectralDeficit_bound hA hf k hδ.le hz).trans
      (mul_le_mul_of_nonneg_left hz.1 (mul_nonneg hB.le hδ.le))
  apply mem_ellipsoid_of_bounds hδ hM hB
  · rw [norm_smul]
    norm_num
    linarith only [norm_sub_le x y,hx.1,hy.1]
  · change ‖D _‖ ≤ _
    rw [map_smul,map_sub,norm_smul]
    norm_num
    linarith only [norm_sub_le (D x) (D y),bound x hx,bound y hy]

/-- Weight matrix and squared radius of the comparison ellipsoid. -/
def recoveryWeight (D : Endom n) (B δ : ℝ) : Endom n :=
  ContinuousLinearMap.id ℝ _ + (Real.sqrt 3*B*δ^2)⁻¹ • D.adjoint.comp D

def recoveryRadius (B M : ℝ) : ℝ := M*Real.sqrt (1+B/Real.sqrt 3)

theorem recoveryWeight_form (D : Endom n) (B δ : ℝ) (x : Space n) :
    ⟪x,recoveryWeight D B δ x⟫ = ‖x‖^2 + ‖D x‖^2/(Real.sqrt 3*B*δ^2) := by
  change ⟪x,x + (Real.sqrt 3*B*δ^2)⁻¹ • D.adjoint (D x)⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,D.adjoint_inner_right,
    real_inner_self_eq_norm_sq,div_eq_inv_mul]

theorem recoveryWeight_positive (D : Endom n) {B δ : ℝ} (hB : 0 ≤ B) :
    (recoveryWeight D B δ).IsPositive :=
  ContinuousLinearMap.isPositive_id.add (D.isPositive_adjoint_comp_self.smul_of_nonneg (by positivity))

theorem recoveryWeight_definite (D : Endom n) {B δ : ℝ} (hB : 0 ≤ B) {x : Space n} (hx : x ≠ 0) :
    0 < ⟪x,recoveryWeight D B δ x⟫ := by
  rw [recoveryWeight_form]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by positivity)

theorem recoveryEllipsoid_eq_sublevel (D : Endom n) {B δ M : ℝ} (hB : 0 ≤ B) :
    recoveryEllipsoid D B δ M = {x | ⟪x,recoveryWeight D B δ x⟫ ≤ (recoveryRadius B M)^2} := by
  ext x
  simp only [recoveryEllipsoid,Set.mem_ofPred_eq,recoveryWeight_form,recoveryRadius,mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 1+B/Real.sqrt 3)]

theorem recoveryEllipsoid_compact (D : Endom n) {B δ M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    IsCompact (recoveryEllipsoid D B δ M) := by
  rw [recoveryEllipsoid_eq_sublevel D hB]
  let R := recoveryRadius B M
  have hR : 0 ≤ R := mul_nonneg hM (Real.sqrt_nonneg _)
  have closed : IsClosed {x | ⟪x,recoveryWeight D B δ x⟫ ≤ R^2} :=
    isClosed_le (continuous_id.inner (recoveryWeight D B δ).continuous) continuous_const
  apply (isCompact_closedBall (0 : Space n) R).of_isClosed_subset closed
  intro x hx
  have hh : ‖x‖^2 + ‖D x‖^2/(Real.sqrt 3*B*δ^2) ≤ R^2 := by
    rwa [← recoveryWeight_form]
  simpa using ((sq_le_sq₀ (norm_nonneg _) hR).mp (by
    linarith only [hh,show 0 ≤ ‖D x‖^2/(Real.sqrt 3*B*δ^2) by positivity]))

section Transfer
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace F] [MeasurableSpace G]

/-- Specialization of the recovery transfer to the covariance ellipsoid. The premise
is exactly the attained ambiguity identity on that ellipsoid at the enlarged radius. -/
theorem covariance_recovery_transfer (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M ε : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) :
    let B := ellipsoidBeta a k δ
    let c := 2+2*B/Real.sqrt 3
    let S := recoveryEllipsoid (spectralDeficit v a k) B δ M
    let K := covarianceClass A k δ M
    (∃ x ∈ S, ‖O x‖ ≤ c*ε ∧ VectorRisk.risk S O T (c*ε) = ‖T x‖) →
      c⁻¹ * VectorRisk.risk S O T (c*ε) ≤ VectorRisk.risk K O T ε ∧
      VectorRisk.risk K O T ε ≤ VectorRisk.risk S O T ε ∧
      ∀ L : F → G, VectorRisk.bounds S O T ε L (VectorRisk.risk S O T ε) →
        VectorRisk.bounds K O T ε L (c*VectorRisk.risk K O T ε) := by
  intro B c S K sharp
  have hB : 0 < B := ellipsoidBeta_pos _ _ _
  have hc : 1 ≤ c := by
    change 1 ≤ 2+2*B/Real.sqrt 3
    linarith [show 0 ≤ 2*B/Real.sqrt 3 by positivity]
  exact VectorRisk.recovery_transfer covarianceClass_compact (recoveryEllipsoid_compact _ hB.le hM)
    (recoveryEllipsoid_outer hA hf k hδ hM) hc
    (fun _ hx => recoveryEllipsoid_inner hA hf k hδ hM hB hx) O T hε sharp

end Transfer
end Paper

