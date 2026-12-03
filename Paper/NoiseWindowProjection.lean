import Paper.FixedExperiment
import Paper.DeepOuter

/-! Spectral projection, reflection and the omitted tail in §12. -/
noncomputable section
namespace Paper.NoiseWindow
open Set ScalarPrice PaperGeometry FixedExperiment LocalGraph
open scoped RealInnerProductSpace
variable {n u z r s : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
abbrev Split (n u z : ℕ) := Space n ≃ₗᵢ[ℝ] HilbertPair (Space u) (Space z)

def projection (e : Split n u z) : Endom n :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (includeHead.comp ((WithLp.fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap))

theorem projected (e : Split n u z) (x : Space n) :
    e (projection e x) = WithLp.toLp 2 ((e x).fst,(0 : Space z)) := e.apply_symm_apply _

theorem norm_omitted (e : Split n u z) (x : Space n) : ‖x-projection e x‖ = ‖(e x).snd‖ := by
  rw [←e.norm_map, map_sub, projected]
  have eq : e x-WithLp.toLp 2 ((e x).fst,(0:Space z))=WithLp.toLp 2 ((0:Space u),(e x).snd) := by
    apply WithLp.ofLp_injective 2; exact Prod.ext (sub_self _) (sub_zero _)
  rw [eq]; exact WithLp.norm_toLp_snd 2 _ _ _

/-- Conjugating an admissible covariance by a nominal symmetry preserves all
choices of leading frame, including at a repeated eigenvalue. -/
theorem symmetry {k : Fin n} {δ M : ℝ} (U : Space n ≃ₗᵢ[ℝ] Space n)
    (comm : ∀ x, U (A x)=A (U x)) {x : Space n} (hx : x∈covarianceClass A k δ M) :
    U x∈covarianceClass A k δ M := by
  obtain ⟨hm,C,hC,hd,w,b,hw,zero⟩ := hx
  let C' := U.toContinuousLinearEquiv.toContinuousLinearMap.comp (C.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨by simpa using hm,C', (ContinuousLinearMap.isPositive_toLinearMap_iff C').mp
    ((LinearMap.isPositive_linearIsometryEquiv_conj_iff U).mpr hC.toLinearMap),?_,fun i => U (w i),b,
    ⟨U.toLinearIsometry.orthonormal_comp_iff.mpr hw.1,hw.2.1,?_⟩,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hd)
    intro y
    have eq : (C'-A) y = U ((C-A) (U.symm y)) := by
      change U (C (U.symm y))-A y = U (C (U.symm y)-A (U.symm y))
      rw [map_sub,comm,U.apply_symm_apply]
    rw [eq,U.norm_map]
    exact ((C-A).le_opNorm _).trans (by rw [U.symm.norm_map]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  · intro i; change U (C (U.symm (U (w i))))=_
    rw [U.symm_apply_apply,hw.2.2,map_smul]
  · intro i hi; simpa using zero i hi

theorem spectral_reflection (hf : OrderedFrame A v a) (idx : Fin u ⊕ Fin z ≃ Fin n)
    {k : Fin n} {δ M : ℝ} {x : Space n} (hx : x∈covarianceClass A k δ M) :
    2 • projection (frameSplit hf.1 idx) x - x ∈ covarianceClass A k δ M := by
  let e := frameSplit hf.1 idx
  let S := (LinearIsometryEquiv.refl ℝ (Space u)).withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ (E:=Space z))
  let U := (e.trans S).trans e.symm
  have comm (y) : U (A y)=A (U y) := by
    apply e.injective
    change e (e.symm (S (e (A y))))=e (A (U y))
    rw [e.apply_symm_apply,frameSplit_diagonal hf,frameSplit_diagonal hf]
    change _=blockDiagonal _ _ (e (e.symm (S (e y))))
    rw [e.apply_symm_apply]; apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (map_neg _ _).symm
  have eq : 2 • projection e x-x=U x := by
    apply e.injective; rw [map_sub,map_nsmul,projected]
    change _=e (e.symm (S (e x)))
    rw [e.apply_symm_apply]; apply WithLp.ofLp_injective 2; apply Prod.ext
    · change 2 • (e x).fst-(e x).fst=(e x).fst; abel
    · change 2 • (0:Space z)-(e x).snd= -(e x).snd; simp
  exact eq ▸ symmetry U comm hx

theorem tail_window (hf : OrderedFrame A v a) (k : Fin n) (idx : Fin u ⊕ Fin z ≃ Fin n)
    {δ M η : ℝ} (hd : 0<δ) (hη : 0<η)
    (far : ∀ j, a (idx (.inr j)) ≤ a k-δ*(1+η⁻¹)) {x : Space n}
    (hx : x∈covarianceClass A k δ M) : ‖x-projection (frameSplit hf.1 idx) x‖≤η*M := by
  obtain ⟨hm,C,hC,dist,w,b,hw,orth⟩ := hx
  obtain ⟨r,s,part,hh,ht⟩ := DeepOuter.exists_ref_indices k
  let e := frameSplit hf.1 idx
  let f := frameSplit hw.1 part
  let I := f.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (includeHead (E:=Space r) (F:=Space s))
  let Z := (WithLp.sndL 2 ℝ (Space u) (Space z)).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let X := Z.comp I
  let H := coordDiag (fun i : Fin r => b (part (.inl i)))
  let L := coordDiag (fun j : Fin z => a (idx (.inr j)))
  have inorm (d) : ‖I d‖=‖d‖ := by
    change ‖f.symm (WithLp.toLp 2 (d,(0:Space s)))‖=‖d‖
    rw [f.symm.norm_map,WithLp.norm_toLp_fst]
  have iz (d) : C (I d)= I (H d) := by
    apply f.injective
    rw [frameSplit_diagonal hw]
    change blockDiagonal _ _ (f (f.symm _))=f (f.symm _)
    rw [f.apply_symm_apply,f.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl ((coordDiag (fun j : Fin s => b (part (.inr j)))).map_zero)
  have zd (y) : Z (A y)=L (Z y) := by
    change (frameSplit hf.1 idx (A y)).snd=_
    rw [frameSplit_diagonal hf]; rfl
  have res : ‖residual H L X‖≤δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hd.le
    intro d
    have eq : residual H L X d= Z ((C-A) (I d)) := by
      change Z (I (H d))-L (Z (I d))=Z (C (I d)-A (I d))
      rw [map_sub,iz,zd]
    rw [eq]
    calc ‖Z ((C-A) (I d))‖ ≤ ‖e ((C-A) (I d))‖ := WithLp.norm_snd_le _ _
         _ ≤ _ := by rw [e.norm_map]; exact ((C-A).le_opNorm _).trans (by rw [inorm]; exact mul_le_mul_of_nonneg_right dist (norm_nonneg _))
  have we := (orderedFrame_weyl hw hf k).trans dist
  have gap := coordinate_gap (fun i : Fin r => b (part (.inl i))) (fun j : Fin z => a (idx (.inr j)))
    (a:=a k-δ) (fun i => (show a k-δ≤b k by linarith [(abs_le.mp we).1]).trans (hw.2.1 (hh i))) far X
  have eq : a k-δ-(a k-δ*(1+η⁻¹))=δ/η := by rw [div_eq_mul_inv]; ring
  rw [eq] at gap
  have bound : ‖X‖≤η := by
    have h := gap.trans res
    have ea : δ/η*‖X‖=(‖X‖/η)*δ := by ring
    rw [ea] at h
    exact (div_le_one hη).mp ((mul_le_iff_le_one_left hd).mp h)
  have member : x∈(leadingSpan w k : Set (Space n)) := (mem_leadingSpan_iff hw.1 k x).mpr orth
  rw [←head_range hw.1 k part hh ht] at member
  obtain ⟨d,dx⟩ := member
  change I d=x at dx
  rw [norm_omitted,←dx]
  exact (X.le_opNorm d).trans (mul_le_mul bound (by rwa [←inorm,dx]) (norm_nonneg _) hη.le)

end Paper.NoiseWindow
