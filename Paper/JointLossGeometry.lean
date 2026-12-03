import Paper.Completion
import Paper.GraphRealization
import Paper.WeightedSylvester
import Paper.RankOne
import Paper.VectorRisk

/-! The exact projection of the rank-one covariance model in Section 4. -/
noncomputable section
namespace Paper.JointLoss
open Set ScalarPrice PaperGeometry
open scoped RealInnerProductSpace

/-- Split off the first standard coordinate, preserving the Euclidean norm. -/
def splitFirst (n : ℕ) : Space (n+1) ≃ₗᵢ[ℝ] HilbertPair ℝ (Space n) where
  toFun x := WithLp.toLp 2 (x 0,WithLp.toLp 2 (fun i : Fin n => x i.succ))
  invFun y := WithLp.toLp 2 (Fin.cons y.fst (fun i => y.snd i))
  left_inv x := by ext i; cases i using Fin.cases <;> simp
  right_inv y := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_add' x y := rfl
  map_smul' t x := rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ]
    change ‖x 0‖^2+(∑ i : Fin n, (x i.succ)^2) = _
    simp [Real.norm_eq_abs,sq_abs]

abbrev AnchorTail (n : ℕ) := HilbertPair ℝ (Space n)
abbrev Coordinates (n : ℕ) := HilbertPair ℝ (AnchorTail n)

def coordinates (n : ℕ) : Space (n+2) ≃ₗᵢ[ℝ] Coordinates n :=
  (splitFirst (n+1)).trans ((LinearIsometryEquiv.refl ℝ ℝ).withLpProdCongr 2 (splitFirst n))

variable {n : ℕ}

def state (s a : ℝ) (z : Space n) : Space (n+2) :=
  (coordinates n).symm (WithLp.toLp 2 (s,WithLp.toLp 2 (a,z)))

def project (n : ℕ) : Space (n+2) →L[ℝ] Space n :=
  (WithLp.sndL 2 ℝ ℝ (Space n)).comp ((WithLp.sndL 2 ℝ ℝ (AnchorTail n)).comp
    (coordinates n).toContinuousLinearEquiv.toContinuousLinearMap)

def observation (n : ℕ) : Space (n+2) →L[ℝ] HilbertPair ℝ ℝ :=
  let e := (coordinates n).toContinuousLinearEquiv.toContinuousLinearMap
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    (((WithLp.fstL 2 ℝ ℝ _).comp e).prod
      ((WithLp.fstL 2 ℝ ℝ _).comp ((WithLp.sndL 2 ℝ ℝ _).comp e)))

@[simp] theorem project_state (s a : ℝ) (z : Space n) : project n (state s a z) = z := by
  change ((coordinates n) ((coordinates n).symm _)).snd.snd = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

@[simp] theorem observation_state (s a : ℝ) (z : Space n) :
    observation n (state s a z) = WithLp.toLp 2 (s,a) := by
  have hs : coordinates n (state s a z) = WithLp.toLp 2 (s,WithLp.toLp 2 (a,z)) :=
    (coordinates n).apply_symm_apply _
  change WithLp.toLp 2 ((coordinates n (state s a z)).fst,(coordinates n (state s a z)).snd.fst) = _
  rw [hs]; rfl

theorem state_norm_sq (s a : ℝ) (z : Space n) : ‖state s a z‖^2 = s^2+a^2+‖z‖^2 := by
  rw [state,LinearIsometryEquiv.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  change ‖s‖^2+‖WithLp.toLp 2 (a,z)‖^2=_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖s‖^2+(‖a‖^2+‖z‖^2)=_
  simp [Real.norm_eq_abs,sq_abs,add_assoc]

def gapOperator (g : Fin n → ℝ) := Sylvester.diagonal (EuclideanSpace.basisFun (Fin n) ℝ) g

theorem gap_apply (g : Fin n → ℝ) (z : Space n) (i : Fin n) : gapOperator g z i = g i*z i := by
  simpa [gapOperator,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using
    Sylvester.diagonal_coord (EuclideanSpace.basisFun (Fin n) ℝ) g i z

def anchorDeficit (g : Fin n → ℝ) : AnchorTail n →L[ℝ] AnchorTail n :=
  blockDiagonal 0 (gapOperator g)

private def transport (e : Space (n+2) ≃ₗᵢ[ℝ] Coordinates n) (S : Coordinates n →L[ℝ] Coordinates n) :
    Endom (n+2) := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (S.comp e.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The diagonal covariance with levels L, α and α−gᵢ, in exactly that
order in the standard coordinates. -/
def nominal (L α : ℝ) (g : Fin n → ℝ) : Endom (n+2) :=
  transport (coordinates n) (blockDiagonal (L • ContinuousLinearMap.id ℝ ℝ)
    (α • ContinuousLinearMap.id ℝ (AnchorTail n)-anchorDeficit g))

private theorem block_positive {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (hA : A.IsPositive) (hB : B.IsPositive) : (blockDiagonal A B).IsPositive := by
  refine ⟨?_,?_⟩
  · intro x y
    change ⟪A x.fst,y.fst⟫+⟪B x.snd,y.snd⟫=⟪x.fst,A y.fst⟫+⟪x.snd,B y.snd⟫
    exact congrArg₂ (·+·) (hA.isSymmetric ..) (hB.isSymmetric ..)
  · intro x
    change 0 ≤ ⟪A x.fst,x.fst⟫+⟪B x.snd,x.snd⟫
    exact add_nonneg (hA.re_inner_nonneg_left _) (hB.re_inner_nonneg_left _)

private theorem gap_positive (g : Fin n → ℝ) (hg : ∀ j, 0 ≤ g j) : (gapOperator g).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ fun i _ =>
    (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (hg i)

private theorem cap_positive (g : Fin n → ℝ) (α : ℝ) (hα : 0 ≤ α) (hcap : ∀ j, g j ≤ α) :
    (α • ContinuousLinearMap.id ℝ (AnchorTail n)-anchorDeficit g).IsPositive := by
  have he : α • ContinuousLinearMap.id ℝ (AnchorTail n)-anchorDeficit g =
      blockDiagonal (α • ContinuousLinearMap.id ℝ ℝ) (gapOperator (fun j => α-g j)) := by
    ext x
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change α*x.fst-0=α*x.fst; ring
    · apply PiLp.ext
      intro j
      change α*x.snd j-gapOperator g x.snd j=gapOperator (fun j => α-g j) x.snd j
      rw [gap_apply,gap_apply]; ring
  rw [he]
  exact block_positive _ _ (ContinuousLinearMap.isPositive_one.smul_of_nonneg hα)
    (gap_positive _ fun j => sub_nonneg.mpr (hcap j))

theorem gap_lower (g : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hg : ∀ i, δ ≤ g i) (z : Space n) :
    δ*‖z‖ ≤ ‖gapOperator g z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [gap_apply,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hδ (hδ.trans (hg i))).mpr (hg i)) (sq_nonneg _)

private theorem eig_gap (g : Fin n → ℝ) {δ lam : ℝ} (hg : ∀ j, δ ≤ g j) (hp : 0 < lam)
    (hev : Module.End.HasEigenvalue (anchorDeficit g).toLinearMap lam) : δ ≤ lam := by
  obtain ⟨v,hv,hne⟩ := hev.exists_hasEigenvector
  have h : anchorDeficit g v = lam • v := Module.End.mem_eigenspace_iff.mp hv
  have hfst := congrArg WithLp.fst h
  change (0:ℝ) = lam*v.fst at hfst
  have hz : v.fst=0 := (mul_eq_zero.mp hfst.symm).resolve_left hp.ne'
  obtain ⟨i,hi⟩ : ∃ i : Fin n, v.snd i ≠ 0 := by
    by_contra! hall
    apply hne
    apply WithLp.ofLp_injective 2
    exact Prod.ext hz (PiLp.ext fun i => hall i)
  have hval := congrArg (fun w : AnchorTail n => w.snd i) h
  change gapOperator g v.snd i = lam*v.snd i at hval
  rw [gap_apply] at hval
  exact (hg i).trans_eq (mul_right_cancel₀ hi hval)

private theorem transported_positive (e : Space (n+2) ≃ₗᵢ[ℝ] Coordinates n)
    (A : Coordinates n →L[ℝ] Coordinates n) (hA : A.IsPositive) : (transport e A).IsPositive := by
  refine ⟨?_,?_⟩
  · intro x y
    change ⟪e.symm (A (e x)),y⟫=⟪x,e.symm (A (e y))⟫
    rw [e.symm.inner_map_eq_flip,← e.inner_map_eq_flip]
    exact hA.isSymmetric _ _
  · intro x
    change 0 ≤ ⟪e.symm (A (e x)),x⟫
    rw [e.symm.inner_map_eq_flip]; exact hA.re_inner_nonneg_left _

private theorem completion_covariance {g : Fin n → ℝ} {L α δ : ℝ} (hδ : 0 ≤ δ)
    (hL : L-α=δ) (hα : 0 ≤ α) (hg : ∀ j, δ ≤ g j) (hcap : ∀ j, g j ≤ α)
    (u : AnchorTail n) (hu : ‖u‖=1) (hbu : ‖anchorDeficit g u‖ ≤ δ) :
    (coordinates n).symm (WithLp.toLp 2 ((0:ℝ),u)) ∈ covarianceClass (nominal L α g) 0 δ 1 := by
  let e := coordinates n
  let b := anchorDeficit g
  have hB : b.IsPositive := block_positive _ _ ContinuousLinearMap.isPositive_zero
    (gap_positive g fun j => hδ.trans (hg j))
  obtain ⟨J,hJ,hP,hJu,hJB⟩ := (exact_capped_completion b α u hB
    (cap_positive g α hα hcap) hu (fun lam hlam hp => hbu.trans (eig_gap g hg hp hlam))).1
  let P := α • ContinuousLinearMap.id ℝ (AnchorTail n) - J
  let C := transport e (blockDiagonal (α • ContinuousLinearMap.id ℝ ℝ) P)
  have hC : C.IsPositive := transported_positive _ _ (block_positive _ _
    (ContinuousLinearMap.isPositive_one.smul_of_nonneg hα) hP)
  let U := e.symm (WithLp.toLp 2 ((0:ℝ),u))
  have hn : ‖U‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [show U=e.symm _ from rfl,e.symm.norm_map,WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0:ℝ)‖^2+‖u‖^2=1^2
    simp [hu]
  apply (rankOne_witness_iff hn).mpr
  refine ⟨C,hC,?_,α,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hδ
    intro x
    have hd : ‖(b-J) (e x).snd‖ ≤ δ*‖(e x).snd‖ :=
      ((b-J).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_rev b J) ▸ hJB ▸ hbu) (norm_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp
    rw [← e.norm_map ((C-nominal L α g) x),← e.norm_map x]
    change ‖e (e.symm _ - e.symm _)‖^2 ≤ (δ*‖e x‖)^2
    rw [map_sub,e.apply_symm_apply,e.apply_symm_apply,WithLp.prod_norm_sq_eq_of_L2,mul_pow,
      WithLp.prod_norm_sq_eq_of_L2 (e x)]
    change ‖α*(e x).fst-L*(e x).fst‖^2 +
      ‖(α • (e x).snd-J (e x).snd) - (α • (e x).snd-b (e x).snd)‖^2 ≤ _
    rw [show α*(e x).fst-L*(e x).fst = (-δ)*(e x).fst by rw [← hL]; ring,
      sub_sub_sub_cancel_left,Real.norm_eq_abs,sq_abs,mul_pow,neg_sq]
    have ht := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mpr hd
    rw [mul_pow] at ht
    change ‖b (e x).snd-J (e x).snd‖^2 ≤ _ at ht
    rw [Real.norm_eq_abs,sq_abs]
    nlinarith only [ht]
  · change e.symm (blockDiagonal _ P (e (e.symm _))) = α • e.symm _
    rw [e.apply_symm_apply,← map_smul]
    apply congrArg e.symm
    apply WithLp.ofLp_injective 2
    change (α*0,α • u - J u) = (α*0,α • u)
    rw [hJu,sub_zero]
  · intro x
    change ⟪e.symm (blockDiagonal _ P (e x)),x⟫ ≤ α*‖x‖^2
    rw [e.symm.inner_map_eq_flip,← e.norm_map x,WithLp.prod_norm_sq_eq_of_L2]
    change (e x).fst*(α*(e x).fst)+⟪α • (e x).snd-J (e x).snd,(e x).snd⟫ ≤ _
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    have hh := hJ.re_inner_nonneg_left (e x).snd
    change 0 ≤ ⟪J (e x).snd,(e x).snd⟫ at hh
    linarith only [hh]

private theorem rescale {A : Endom (n+2)} {x : Space (n+2)} {δ M N c : ℝ}
    (hx : x ∈ covarianceClass A 0 δ M) (h : ‖c • x‖ ≤ N) :
    c • x ∈ covarianceClass A 0 δ N := by
  obtain ⟨_,C,hC,hd,V,b,hf,hx⟩ := hx
  exact ⟨h,C,hC,hd,V,b,hf,fun i hi => by simp [real_inner_smul_right,hx i hi]⟩

/-- For each allowed tail the same nonnegative anchor realizes that tail
and its negative, with norm exactly M in both cases. -/
theorem anchored_state {g : Fin n → ℝ} {L α δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hL : L-α=δ) (hα : 0 ≤ α) (hg : ∀ j, δ ≤ g j) (hcap : ∀ j, g j ≤ α)
    {z : Space n} (hz : ‖gapOperator g z‖ ≤ M*δ) :
    state 0 (Real.sqrt (M^2-‖z‖^2)) z ∈ covarianceClass (nominal L α g) 0 δ M := by
  let a := Real.sqrt (M^2-‖z‖^2)
  let w := WithLp.toLp 2 (a,z)
  let u := M⁻¹ • w
  have hzM : ‖z‖ ≤ M := by nlinarith only [hδ,(gap_lower g hδ.le hg z).trans hz]
  have ha : 0 ≤ M^2-‖z‖^2 := sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hM.le).mpr hzM)
  have hw : ‖w‖ = M := by
    apply (sq_eq_sq₀ (norm_nonneg _) hM.le).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖^2+‖z‖^2=M^2
    rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt ha]; ring
  have hu : ‖u‖=1 := by rw [show u=M⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hM),hw,inv_mul_cancel₀ hM.ne']
  have hb : ‖anchorDeficit g u‖ ≤ δ := by
    rw [show u=M⁻¹ • w from rfl,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)]
    have he : ‖anchorDeficit g w‖ = ‖gapOperator g z‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0:ℝ)‖^2 + ‖gapOperator g z‖^2 = _
      simp
    rw [he,← div_eq_inv_mul,div_le_iff₀ hM]
    simpa only [mul_comm δ M] using hz
  have hi := completion_covariance hδ.le hL hα hg hcap u hu hb
  have heq : M • (coordinates n).symm (WithLp.toLp 2 ((0:ℝ),u)) = state 0 a z := by
    rw [← map_smul]
    apply congrArg (coordinates n).symm
    apply WithLp.ofLp_injective 2
    change (M*0,M • (M⁻¹ • w)) = (0,w)
    simp [smul_smul,hM.ne']
  have hsize : ‖state 0 a z‖=M := by
    apply (sq_eq_sq₀ (norm_nonneg _) hM.le).mp
    rw [state_norm_sq,Real.sq_sqrt ha]; ring
  exact heq ▸ rescale hi (heq.symm ▸ hsize.le)

theorem project_norm_le (x : Space (n+2)) : ‖project n x‖ ≤ ‖x‖ := by
  let e := coordinates n
  change ‖(e x).snd.snd‖ ≤ ‖x‖
  exact (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space n) (e x).snd).trans
    ((WithLp.norm_snd_le (p := 2) (α := ℝ) (β := AnchorTail n) (e x)).trans_eq (e.norm_map x))

private theorem nominal_projection (L α : ℝ) (g : Fin n → ℝ) (x : Space (n+2)) :
    project n (nominal L α g x) = α • (project n x)-gapOperator g (project n x) := by
  let e := coordinates n
  change (e (e.symm _)).snd.snd = _
  rw [e.apply_symm_apply]
  rfl

private theorem unit_project {g : Fin n → ℝ} {L α δ : ℝ} (hL : L-α=δ)
    (hg : ∀ j, 0 ≤ g j) {u : Space (n+2)} (hu : ‖u‖=1)
    (hk : u ∈ covarianceClass (nominal L α g) 0 δ 1) :
    ‖gapOperator g (project n u)‖ ≤ δ := by
  let A := nominal L α g
  obtain ⟨C,hC,hd,lam,he,hmax⟩ := (rankOne_witness_iff hu).mp hk
  let w := state 1 0 (0:Space n)
  have hw : ‖w‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [w,state_norm_sq]
  have haw : A w=L • w := by
    let e := coordinates n
    change e.symm (blockDiagonal _ _ (e (e.symm _))) = L • e.symm _
    rw [e.apply_symm_apply,← map_smul]
    apply congrArg e.symm
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · change (α • (0:AnchorTail n) - anchorDeficit g 0) = L • (0:AnchorTail n)
      simp
  have hdiff := ((C-A).le_opNorm w).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [hw,mul_one] at hdiff
  have hab := (abs_real_inner_le_norm ((C-A) w) w).trans
    (show ‖(C-A) w‖*‖w‖ ≤ δ by simpa [hw] using hdiff)
  change |⟪C w-A w,w⟫| ≤ δ at hab
  rw [inner_sub_left,haw,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at hab
  have hlam : 0 ≤ lam-α := by
    have hm := hmax w
    rw [hw,one_pow,mul_one] at hm
    linarith [(abs_le.mp hab).1]
  let z := project n u
  have hj : project n ((C-A) u) = (lam-α) • z + gapOperator g z := by
    change project n (C u-A u) = _
    rw [map_sub,he,map_smul,nominal_projection,sub_smul]
    change lam • z - (α • z-gapOperator g z) = _
    abel
  have hj' : ‖(lam-α) • z+gapOperator g z‖ ≤ δ := by
    rw [← hj]
    refine (project_norm_le _).trans (((C-A).le_opNorm u).trans ?_)
    simpa [hu] using hd
  have hG := (gap_positive g hg).re_inner_nonneg_right z
  change 0 ≤ ⟪z,gapOperator g z⟫ at hG
  apply le_trans _ hj'
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real,real_inner_smul_left]
  nlinarith only [mul_nonneg hlam hG,sq_nonneg ‖(lam-α) • z‖]

/-- Homogeneous leakage for every state in the original covariance class. -/
theorem projected_bound {g : Fin n → ℝ} {L α δ M : ℝ} (hL : L-α=δ)
    (hg : ∀ j, 0 ≤ g j) {x : Space (n+2)}
    (hx : x ∈ covarianceClass (nominal L α g) 0 δ M) :
    ‖gapOperator g (project n x)‖ ≤ δ*‖x‖ := by
  by_cases hz : x=0
  · simp [hz]
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := norm_smul_inv_norm hz
  have hi := unit_project hL hg hu (rescale hx hu.le)
  change ‖gapOperator g (project n (‖x‖⁻¹ • x))‖ ≤ δ at hi
  rw [map_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
    ← div_eq_inv_mul,div_le_iff₀ (norm_pos_iff.mpr hz)] at hi
  exact hi

/-- The projected covariance class is exactly the weighted Euclidean ball. -/
theorem projected_class {g : Fin n → ℝ} {L α δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hL : L-α=δ) (hα : 0 ≤ α) (hg : ∀ j, δ ≤ g j) (hcap : ∀ j, g j ≤ α) :
    project n '' covarianceClass (nominal L α g) 0 δ M = {z | ‖gapOperator g z‖ ≤ M*δ} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (projected_bound hL (fun i => hδ.le.trans (hg i)) hx).trans
      ((mul_le_mul_of_nonneg_left hx.1 hδ.le).trans_eq (mul_comm ..))
  · intro hz
    exact ⟨_,anchored_state hδ hM hL hα hg hcap hz,project_state ..⟩

/-- Equation (projected-risk) for arbitrary observations and vector targets
factoring through the tail projection. -/
theorem projected_risk {g : Fin n → ℝ} {L α δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hL : L-α=δ) (hα : 0 ≤ α) (hg : ∀ j, δ ≤ g j) (hcap : ∀ j, g j ≤ α)
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) (ε : ℝ) :
    VectorRisk.risk (covarianceClass (nominal L α g) 0 δ M) (O.comp (project n)) (T.comp (project n)) ε =
      VectorRisk.risk {z | ‖gapOperator g z‖ ≤ M*δ} O T ε := by
  rw [← projected_class hδ hM hL hα hg hcap]
  unfold VectorRisk.risk
  congr 1
  ext r
  constructor
  · rintro ⟨f,hf,hr,h⟩
    refine ⟨f,hf,hr,?_⟩
    rintro _ ⟨x,hx,rfl⟩ e he
    exact h x hx e he
  · rintro ⟨f,hf,hr,h⟩
    exact ⟨f,hf,hr,fun x hx e he => h _ (mem_image_of_mem _ hx) e he⟩

end Paper.JointLoss
