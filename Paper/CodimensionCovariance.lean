import Paper.CodimensionRisk
import Paper.JointOuter
import Paper.Noise
import Paper.GapSharpness

/-! The target-dimension and observation-rank upper bounds for the actual covariance class. -/
noncomputable section
namespace Paper.Codimension
open Set ScalarPrice Target Moment JointOuter Metric
open scoped RealInnerProductSpace Pointwise ENNReal
variable {n m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem covariance_rank_positive (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    {δ M ε : ℝ} (hδ : 0<δ) (hM : 0<M) (hε : 0≤ε)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let K := covarianceClass A k δ M
    ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε L
      (min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((m:ℝ)+1)))*(3*VectorRisk.risk K O T (ε/3))) := by
  intro K
  obtain ⟨C,_,cp,cv,so,squares,outer,inner⟩ := exists_joint_outer hA hf k hδ.le hM.le
  have cn : C ∈ nhds 0 := by
    let b := fun x : Space n => 2*‖x‖+(2/(Real.sqrt 3*δ))*‖spectralDeficit v a k x‖
    have cont : Continuous b := by dsimp [b]; fun_prop
    have small : b ⁻¹' Iio M ∈ nhds 0 := cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [b] using hM))
    apply Filter.mem_of_superset small
    intro x hx
    exact outer (halfDiff_subset_hull (fun _ => covarianceClass_neg) (realizable_differences hA hf k hδ x hx.le))
  let e := (frameBasis hf.1).repr
  let S := e '' C
  have coord (i) (x : Space n) : e x i=⟪v i,x⟫ := by simp [e,OrthonormalBasis.repr_apply_apply,frameBasis_apply]
  have ssolid : ∀ x ∈ S, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) → y ∈ S := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    refine ⟨e.symm y,so _ hx _ (fun i => ?_),e.apply_symm_apply _⟩
    rw [←coord,←coord,e.apply_symm_apply]; exact hy i
  have sq : coordinateSquares S=nominalSquares v '' C := by
    unfold coordinateSquares S
    rw [Set.image_image]
    congr 1; funext x i; simp [coord,nominalSquares]
  let R := VectorRisk.risk K O T (ε/3)
  have hR : 0 ≤ R := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  let O' := O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T' := T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have bd (z) (hz : z ∈ S) (obs : ‖O' z‖ ≤ ε) : ‖T' z‖ ≤ 3*R := by
    obtain ⟨x,hx,rfl⟩ := hz
    have h := VectorRisk.ambiguity_le_vector_risk covarianceClass_compact O T (inner x hx) (ε := ε/3) (by
      rw [map_smul,norm_smul,Real.norm_eq_abs]; norm_num
      have hh : ‖O x‖ ≤ ε := by simpa [O'] using obs
      linarith)
    rw [map_smul,norm_smul,Real.norm_eq_abs] at h; norm_num at h
    change ‖T (e.symm (e x))‖ ≤ _
    rw [e.symm_apply_apply]; change _ ≤ 3*VectorRisk.risk K O T (ε/3)
    linarith
  have nh : S ∈ nhds 0 := by simpa using e.toHomeomorph.isOpenMap.image_mem_nhds cn
  obtain ⟨L,hL⟩ := body_recovery O' T' (cp.image e.continuous) (cv.linear_image e.toLinearMap) nh ssolid
    (sq.symm ▸ squares) hε (mul_nonneg (by norm_num) hR) bd
  refine ⟨L,hL.1,fun x hx y hy => ?_⟩
  simpa [O',T'] using hL.2 (e x) (mem_image_of_mem _ (outer (subset_convexHull ℝ K hx))) y hy

private theorem subspace_ball_decoder (P : Submodule ℝ (Space n)) {M ε : ℝ} (hM : 0<M) (hε : 0≤ε)
    {K : Set (Space n)} (eq : ∀ x, x ∈ K ↔ x ∈ P ∧ ‖x‖ ≤ M) (hK : IsCompact K)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε L (VectorRisk.risk K O T ε) := by
  let B := {x : P | ⟪x,ContinuousLinearMap.id ℝ P x⟫ ≤ M^2}
  have mem (u : P) : u ∈ B ↔ ‖(u : Space n)‖ ≤ M := by
    change ⟪u,u⟫ ≤ M^2 ↔ ‖u‖ ≤ M
    rw [real_inner_self_eq_norm_sq,sq_le_sq₀ (norm_nonneg _) hM.le]
  have pos (u : P) (hu : u ≠ 0) : 0 < ⟪u,ContinuousLinearMap.id ℝ P u⟫ := by
    change 0<⟪u,u⟫; rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  let O' := O.comp P.subtypeL
  let T' := T.comp P.subtypeL
  obtain ⟨x,hx,ho,hr⟩ := Ellipsoid.risk_eq_max (ContinuousLinearMap.id ℝ P) O' T'
    ContinuousLinearMap.isPositive_id pos hM hε
  obtain ⟨L,hL⟩ := Ellipsoid.linear_optimal (ContinuousLinearMap.id ℝ P) O' T'
    ContinuousLinearMap.isPositive_id pos hM hε
  have byx := (mem x).mp hx
  have m : (x : Space n) ∈ halfDiff K := by
    refine ⟨x,(eq _).mpr ⟨x.property,byx⟩,-(x:Space n),(eq _).mpr ⟨P.neg_mem x.property,by simpa using byx⟩,?_⟩
    rw [sub_neg_eq_add,←two_smul ℝ,smul_smul]; norm_num
  have le : VectorRisk.risk B O' T' ε ≤ VectorRisk.risk K O T ε :=
    hr.trans_le (VectorRisk.ambiguity_le_vector_risk hK O T m ho)
  refine ⟨L,hL.1.trans le,fun v hv y hy => ?_⟩
  obtain ⟨vp,vM⟩ := (eq v).mp hv
  exact (hL.2 ⟨v,vp⟩ ((mem _).mpr vM) _ hy).trans le

/-- A degenerate spectral parameter gives an exact linear decoder at every noise radius. -/
theorem degenerate_linear_decoder (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    {δ M ε : ℝ} (hd : 0≤δ) (hm : 0≤M) (he : 0≤ε)
    (hdeg : M=0 ∨ δ=0 ∨ ∀ i, a k-2*δ≤a i)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let K := covarianceClass A k δ M
    ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε L (VectorRisk.risk K O T ε) := by
  intro K
  rcases hm.eq_or_lt with z|hM
  · have hz : 0 ≤ VectorRisk.risk K O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
    refine ⟨0,hz,fun x hx _ _ => ?_⟩
    have nx : x=0 := norm_le_zero_iff.mp (hx.1.trans_eq z.symm)
    simpa [nx] using hz
  rcases hdeg with h|h|h
  · exact False.elim (hM.ne' h)
  · let P : Submodule ℝ (Space n) := ⨅ i : {i : Fin n // a i<a k}, (innerSL ℝ (v i.val)).ker
    apply subspace_ball_decoder P hM he _ covarianceClass_compact
    intro x
    change x ∈ covarianceClass A k δ M ↔ _
    rw [h,covariance_zero_radius hA hf]
    change (‖x‖ ≤ M ∧ _) ↔ _
    simp only [P,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall,and_comm]
    rfl
  · apply subspace_ball_decoder ⊤ hM he _ covarianceClass_compact
    intro x
    change x ∈ covarianceClass A k δ M ↔ _
    rw [covariance_no_deep_tail hA hf k hd h]; simp

theorem covariance_rank_bound (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    {δ M ε : ℝ} (hδ : 0≤δ) (hM : 0≤M) (hε : 0≤ε) (hp : 0<p)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let K := covarianceClass A k δ M
    VectorRisk.linearRisk K O T ε ≤
      (3*min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((m:ℝ)+1)))) * VectorRisk.risk K O T ε := by
  intro K
  let c := min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((m:ℝ)+1)))
  have cp : 1 ≤ c := by
    apply le_min
    · exact (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hp)
    · have l := Real.log_nonneg (show (1:ℝ) ≤ (m:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) m])
      have s : 1 ≤ Real.sqrt (1+Real.log ((m:ℝ)+1)) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      linarith
  have hz : 0 ≤ VectorRisk.risk K O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  have inf {r : ℝ} {L : Space m →L[ℝ] Space p} (h : VectorRisk.bounds K O T ε L r) :
      VectorRisk.linearRisk K O T ε ≤ r :=
    csInf_le (show BddBelow {s | ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε L s}
      from ⟨0,fun _ ⟨_,hh⟩ => hh.1⟩) ⟨L,h⟩
  have cheap : VectorRisk.linearRisk K O T ε ≤ VectorRisk.risk K O T ε →
      VectorRisk.linearRisk K O T ε ≤ (3*c)*VectorRisk.risk K O T ε := by
    intro h
    exact h.trans (le_mul_of_one_le_left hz (by change 1 ≤ 3*c; linarith only [cp]))
  by_cases hdeg : M=0 ∨ δ=0
  · obtain ⟨L,hL⟩ := degenerate_linear_decoder hA hf k hδ hM hε (hdeg.imp_right Or.inl) O T
    exact cheap (inf hL)
  obtain ⟨L,hL⟩ := covariance_rank_positive hA hf k (lt_of_le_of_ne hδ (fun h => hdeg (.inr h.symm)))
    (lt_of_le_of_ne hM (fun h => hdeg (.inl h.symm))) hε O T
  have mono := VectorRisk.risk_mono covarianceClass_compact (Subset.rfl (s := K)) O T
    (show ε/3 ≤ ε from div_le_self hε (by norm_num))
  exact (inf hL).trans (by
    change c*(3*_) ≤ (3*c)*_
    rw [←mul_assoc,mul_comm c]
    exact mul_le_mul_of_nonneg_left mono (mul_nonneg (by norm_num) (zero_le_one.trans cp)))
end Paper.Codimension
