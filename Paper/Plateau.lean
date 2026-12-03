import Paper.Spectrum
import Paper.VectorRisk
import Paper.FullState
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

/-- A cutoff eigenvalue may be tied. For each vector in the closed upper
spectral subspace, rotate the frame inside that one eigenspace to retain it. -/
theorem rotate_cutoff (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) (x : Space n) (ht : ∀ i, a i < a k → ⟪v i,x⟫ = 0) :
    ∃ u, OrderedFrame A u a ∧ ∀ i, k < i → ⟪u i,x⟫ = 0 := by
  let T := Module.End.eigenspace A.toLinearMap (a k)
  let t := T.starProjection x
  let p := x - t
  have htT : t ∈ T := T.starProjection_apply_mem x
  have hpT : p ∈ Tᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hvT : v k ∈ T := Module.End.mem_eigenspace_iff.mpr (hf.2.2 k)
  have hev : A t = a k • t := Module.End.mem_eigenspace_iff.mp htT
  have hip (i : Fin n) (hi : k < i) : ⟪v i,p⟫ = 0 := by
    by_cases eq : a i = a k
    · exact (T.mem_orthogonal p).mp hpT (v i)
        (Module.End.mem_eigenspace_iff.mpr (eq ▸ hf.2.2 i))
    have hv := hA.inner_left_eq_inner_right (v i) t
    rw [hf.2.2,hev,real_inner_smul_left,real_inner_smul_right] at hv
    have hzero : ⟪v i,t⟫ = 0 := by
      apply (mul_eq_zero.mp (show (a i-a k)*⟪v i,t⟫ = 0 by linarith)).resolve_left
      exact sub_ne_zero.mpr eq
    change ⟪v i,x-t⟫ = 0
    rw [inner_sub_right,hzero,ht i (lt_of_le_of_ne (hf.2.1 hi.le) eq),sub_zero]
  let d := ‖t‖ • v k - t
  have hd : d ∈ T := T.sub_mem (T.smul_mem _ hvT) htT
  let R := (Submodule.span ℝ ({d} : Set (Space n))).orthogonal.reflection
  have hswap : R (‖t‖ • v k) = t := Submodule.reflection_sub (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),hf.1.norm_eq_one,mul_one])
  have hfix : R p = p :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((T.mem_orthogonal _).mp hpT d hd))
  have form (y : Space n) : R y = -(2 • (⟪d,y⟫ / ‖d‖^2) • d - y) := by
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    simp
  have eigD : A d = a k • d := Module.End.mem_eigenspace_iff.mp hd
  have comm (y : Space n) : A (R y) = R (A y) := by
    rw [form,form,map_neg,map_sub,map_nsmul,map_smul,eigD,
      ← hA.inner_left_eq_inner_right,eigD,real_inner_smul_left]
    module
  refine ⟨fun i => R (v i), ⟨R.toLinearIsometry.orthonormal_comp_iff.mpr hf.1,hf.2.1,
    fun i => by rw [comm,hf.2.2,map_smul]⟩,fun i hi => ?_⟩
  have hrep : R (p + ‖t‖ • v k) = x := by rw [map_add,hfix,hswap]; exact sub_add_cancel _ _
  rw [← hrep,R.inner_map_map,inner_add_right,hip i hi,real_inner_smul_right,
    orthonormal_iff_ite.mp hf.1,if_neg (ne_of_gt hi)]
  ring

/-- Equation (2.2) in any fixed ordered frame: a vector lies in some compatible
leading space exactly when it is orthogonal to the eigenvectors strictly below the cutoff. -/
theorem union_leading_spaces_eq (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) (x : Space n) :
    (∃ w c, OrderedFrame A w c ∧ x ∈ leadingSpan w k) ↔
      ∀ i, a i < a k → ⟪v i,x⟫ = 0 := by
  constructor
  · rintro ⟨w,c,hw,hx⟩ i hi
    have eq : a k = c k := by
      have h := orderedFrame_weyl hf hw k
      exact sub_eq_zero.mp (by simpa using h)
    have annihilate : leadingSpan w k ≤ LinearMap.ker (innerSL ℝ (v i)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hsep : a i < c j := (hi.trans_eq eq).trans_le (hw.2.1 hj)
      have same := hA.inner_left_eq_inner_right (v i) (w j)
      rw [hf.2.2,hw.2.2,real_inner_smul_left,real_inner_smul_right] at same
      change ⟪v i,w j⟫ = 0
      exact (mul_eq_zero.mp (show (a i-c j)*⟪v i,w j⟫=0 by linarith)).resolve_left
        (sub_ne_zero.mpr hsep.ne)
    exact annihilate hx
  · intro ht
    obtain ⟨w,hw,hm⟩ := rotate_cutoff hA hf k x ht
    exact ⟨w,a,hw,(mem_leadingSpan_iff hw.1 k x).mpr hm⟩

/-- Spectral subspace of the nominal covariance above the closed cutoff. -/
def plateau (v : Fin n → Space n) (a : Fin n → ℝ) (k : Fin n) (δ : ℝ) :
    Submodule ℝ (Space n) :=
  Submodule.span ℝ (v '' {i | a k - 2*δ ≤ a i})

private def flatten (τ δ t : ℝ) : ℝ :=
  if τ < t then t else if τ-2*δ ≤ t then max 0 (τ-δ) else t

private theorem flatten_monotone {τ δ : ℝ} (hτ : 0 ≤ τ) (hd : 0 ≤ δ) :
    Monotone (flatten τ δ) := by
  intro x y h
  unfold flatten
  split_ifs <;> grind [le_max_left,le_max_right,max_le]

private theorem flatten_close {τ δ t : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t) :
    |flatten τ δ t - t| ≤ δ := by
  unfold flatten
  split_ifs <;> rw [abs_le] <;> grind [le_max_left,le_max_right,max_le]

/-- The entire amplitude ball of the plateau is feasible, including all repeated
cutoff eigenvalues and the zero-uncertainty case, first part of (3.2). -/
theorem plateau_ball_subset (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hd : 0 ≤ δ) {x : Space n} (hm : ‖x‖ ≤ M)
    (hx : x ∈ plateau v a k δ) : x ∈ covarianceClass A k δ M := by
  classical
  have ha (i : Fin n) : 0 ≤ a i := by
    simpa [hf.2.2,real_inner_smul_left,real_inner_self_eq_norm_sq,hf.1.norm_eq_one]
      using hA.inner_nonneg_left (v i)
  let c := fun i => flatten (a k) δ (a i)
  let C : Endom n := ∑ i, c i • InnerProductSpace.rankOne ℝ (v i) (v i)
  have hc (i : Fin n) : 0 ≤ c i := by
    dsimp [c,flatten]
    split_ifs <;> first | exact ha i | exact le_max_left _ _
  have hC : C.IsPositive := ContinuousLinearMap.isPositive_sum _ (fun i _ =>
    (InnerProductSpace.isPositive_rankOne_self (𝕜 := ℝ) (v i)).smul_of_nonneg (hc i))
  have ce (i : Fin n) : C (v i) = c i • v i := by
    change (∑ j, c j • InnerProductSpace.rankOne ℝ (v j) (v j)) (v i) = _
    first | rw [sum_apply] | rw [ContinuousLinearMap.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [InnerProductSpace.rankOne_apply,hf.1.norm_eq_one]
    · intro j _ hji
      simp [InnerProductSpace.rankOne_apply,orthonormal_iff_ite.mp hf.1,hji]
    · simp
  have hcf : OrderedFrame C v c := ⟨hf.1,(flatten_monotone (ha k) hd).comp_antitone hf.2.1,ce⟩
  have close : ‖C-A‖ ≤ δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ hd
    intro y
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg y))).mp
    rw [← frame_parseval hf.1, mul_pow, ← frame_parseval hf.1 y, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change ⟪v i,C y-A y⟫ ^ 2 ≤ _
    rw [inner_sub_right, ← hC.inner_left_eq_inner_right, ← hA.inner_left_eq_inner_right,
      ce,hf.2.2,real_inner_smul_left,real_inner_smul_left,← sub_mul,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := flatten_close (τ := a k) hd (ha i)
    exact (sq_le_sq₀ (abs_nonneg _) hd).mpr h |> fun hh => by simpa [c] using hh
  have tail (i : Fin n) (hi : c i < c k) : ⟪v i,x⟫ = 0 := by
    have below : a i < a k - 2*δ := by
      by_contra! hab
      have hcut : c k = max 0 (a k-δ) := by
        simp only [c,flatten,lt_irrefl,if_false,if_pos (show a k-2*δ ≤ a k by linarith)]
      rw [hcut] at hi
      dsimp [c,flatten] at hi
      split_ifs at hi <;> grind [ha k, le_max_left,le_max_right,max_le]
    have inc : plateau v a k δ ≤ LinearMap.ker (innerSL ℝ (v i)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change ⟪v i,v j⟫ = 0
      rw [orthonormal_iff_ite.mp hf.1, if_neg]
      rintro rfl
      exact (not_le_of_gt below) hj
    exact inc hx
  obtain ⟨u,hU,hu⟩ := rotate_cutoff hC hcf k x tail
  exact ⟨hm,C,hC,close,u,c,hU,hu⟩

/-- Exact exhaustion of the amplitude ball, equation (3.3). -/
theorem covariance_exhaustion {A : Endom (n+1)} {v : Fin (n+1) → Space (n+1)}
    {a : Fin (n+1) → ℝ} (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin (n+1)) {δ M : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) :
    covarianceClass A k δ M = Metric.closedBall 0 M ↔ a k - a (Fin.last n) ≤ 2*δ := by
  classical
  constructor
  · intro hb
    by_contra! h
    let l := Fin.last n
    let x := M • v l
    have hn : ‖x‖ = M := by simp [x,norm_smul,Real.norm_eq_abs,abs_of_pos hm,hf.1.norm_eq_one]
    have hx : x ∈ covarianceClass A k δ M := by rw [hb]; simpa using hn.le
    have hz := covariance_deep_tail_eq_zero hf hx (fun i hi => by
      have hne : i ≠ l := by rintro rfl; dsimp [l] at hi; linarith
      simp [x,real_inner_smul_right,orthonormal_iff_ite.mp hf.1,hne])
    exact hm.ne' (by simpa [hz] using hn.symm)
  · intro h
    ext x
    constructor
    · intro hx; simpa using hx.1
    · intro hx
      have hm' : ‖x‖ ≤ M := by simpa using hx
      apply plateau_ball_subset hA hf k hd hm'
      have hexp := (frameBasis hf.1).sum_repr' x
      rw [← hexp]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      rw [frameBasis_apply]
      apply Submodule.subset_span
      refine ⟨i,?_,rfl⟩
      have hl := hf.2.1 (Fin.le_last i)
      change a k - 2*δ ≤ a i
      linarith

/-- Orthogonal projection with the plateau itself as its codomain. -/
abbrev plateauProjection (F : Submodule ℝ (Space n)) : Space n →L[ℝ] F := by
  first | exact F.orthogonalProjectionOnto | exact F.orthogonalProjection

/-- The constructive upper bound in Proposition 3.4. The observations take values
in the plateau itself and the decoder is its inclusion into the ambient space. -/
theorem plateau_projection_gain (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) :
    let F := plateau v a k δ
    ∃ r < M, VectorRisk.bounds (covarianceClass A k δ M) (plateauProjection F)
      (ContinuousLinearMap.id ℝ (Space n)) 0 F.subtypeL r := by
  let F := plateau v a k δ
  let K := covarianceClass A k δ M
  have hne : K.Nonempty := ⟨0, zero_mem_covarianceClass hA hd hm.le⟩
  have hc : Continuous (fun x : Space n => ‖Fᗮ.starProjection x‖) :=
    Fᗮ.starProjection.continuous.norm
  obtain ⟨z,hz,hmax⟩ := covarianceClass_compact.exists_isMaxOn hne hc.continuousOn
  refine ⟨‖Fᗮ.starProjection z‖,?_,norm_nonneg _,?_⟩
  · have upper := (Fᗮ.norm_starProjection_apply_le z).trans hz.1
    apply lt_of_le_of_ne upper
    intro he
    have heq : ‖Fᗮ.starProjection z‖ = ‖z‖ :=
      le_antisymm (Fᗮ.norm_starProjection_apply_le z) (he ▸ hz.1)
    have hzF := (Fᗮ.mem_iff_norm_starProjection z).mpr heq
    have h0 := covariance_deep_tail_eq_zero hf hz (fun i hi =>
      (F.mem_orthogonal z).mp hzF (v i) (Submodule.subset_span ⟨i,hi,rfl⟩))
    have hM : 0 = M := by simpa [h0] using he
    exact hm.ne' hM.symm
  · intro x hx e he
    have he0 := norm_le_zero_iff.mp he
    rw [he0,add_zero]
    change ‖F.starProjection x - x‖ ≤ _
    rw [norm_sub_rev]
    have h := hmax hx
    simpa [Submodule.starProjection_orthogonal_val] using h

/-- The dimension obstruction of Proposition 3.4 for linear observations.
Here the estimator may still be an arbitrary Borel map. -/
theorem plateau_lower_linear_observation {m : ℕ} (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hd : 0 ≤ δ) (hm : 0 < M)
    (O : Space n →L[ℝ] Space m) (hcount : m < Module.finrank ℝ (plateau v a k δ)) :
    M ≤ VectorRisk.risk (covarianceClass A k δ M) O (ContinuousLinearMap.id ℝ _) 0 := by
  let F := plateau v a k δ
  let f := O.toLinearMap.comp F.subtype
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simpa [Space] using hcount))
  have hzO : O (z : Space n) = 0 := hz
  have hzpos : 0 < ‖(z : Space n)‖ := norm_pos_iff.mpr (fun h => hn (Subtype.ext h))
  let x := (M/‖(z : Space n)‖) • (z : Space n)
  have hxM : ‖x‖ = M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hm.le hzpos.le),div_mul_cancel₀ _ hzpos.ne']
  have hx := plateau_ball_subset hA hf k hd hxM.le (F.smul_mem _ z.property)
  have hzero : O x = 0 := by simp [x,hzO]
  have contra := (fullState_gain_iff_boundary O covarianceClass_compact ⟨x,hx⟩ hm
    (le_refl 0) (fun _ h => h.1) (fun _ h => covarianceClass_neg h))
  apply le_of_not_gt
  intro h
  have impossible := contra.2.mp (contra.1.mp h) x hx hxM
  simp [hzero] at impossible

end Paper
