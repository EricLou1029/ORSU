import Paper.TwoLevelNominal
import Paper.TwoLevelSubspace
import Paper.RankOneHull

/-! Exact membership of the original covariance state class for two spectral levels. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ}

private theorem forward {V : Submodule ℝ (Space (n+1))} {a b δ M : ℝ}
    (hb : 0≤b) (hδ : 0≤δ) (hg : 2*δ<a-b) (k : Fin (n+1))
    (rank : k.val<Module.finrank ℝ V) {x : Space (n+1)}
    (hx : x∈covarianceClass (nominal V a b) k δ M) :
    ‖Vᗮ.starProjection x‖≤sine δ (a-b)*‖x‖ := by
  obtain ⟨_,C,hC,hd,w,c,hw,orth⟩ := hx
  let A := nominal V a b
  have hA := nominal_pos V (by linarith : 0≤a) hb
  let t := ((a+b)/2)
  let B := C-t • ContinuousLinearMap.id ℝ _
  let S := leadingSpan w k
  have sx : x∈S := (mem_leadingSpan_iff hw.1 k _).mpr orth
  have inv (z : S) : B z∈S := by
    apply (mem_leadingSpan_iff hw.1 k _).mpr
    intro i hi
    have iz := (mem_leadingSpan_iff hw.1 k _).mp z.property i hi
    change ⟪w i,C z-t • (z:Space (n+1))⟫=0
    rw [inner_sub_right,real_inner_smul_right,←hC.inner_left_eq_inner_right,hw.2.2,real_inner_smul_left,iz]; ring
  let F := hA.toLinearMap.isSymmetric
  let nd : Module.finrank ℝ (Space (n+1))=n+1 := finrank_euclideanSpace_fin
  have hf : OrderedFrame A (F.eigenvectorBasis nd) (F.eigenvalues nd) :=
    ⟨(F.eigenvectorBasis nd).orthonormal,F.eigenvalues_antitone nd,F.apply_eigenvectorBasis nd⟩
  have val := cutoff_value V (by linarith : b<a) hb hf k rank
  have we := (orderedFrame_weyl hw hf k).trans hd
  rw [val] at we
  have floor : t<c k := by dsimp [t]; linarith [((abs_le.mp we).1)]
  have pos (z : S) (uz : ‖z‖=1) : 0<⟪B z,(z:Space (n+1))⟫ := by
    have uz' : ‖(z:Space (n+1))‖=1 := uz
    have h := Finset.sum_le_sum (s:=Finset.univ) (f:=fun i => c k*⟪w i,(z:Space (n+1))⟫^2)
      (g:=fun i => c i*⟪w i,(z:Space (n+1))⟫^2) (fun i _ => by
        by_cases hi : i≤k
        · exact mul_le_mul_of_nonneg_right (hw.2.1 hi) (sq_nonneg _)
        · rw [(mem_leadingSpan_iff hw.1 k _).mp z.property i (lt_of_not_ge hi)]; simp)
    rw [←Finset.mul_sum,frame_parseval hw.1,uz',one_pow,mul_one,←frame_rayleigh hw] at h
    change 0<⟪C z-t • (z:Space (n+1)),(z:Space (n+1))⟫
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,uz',one_pow,mul_one,real_inner_comm]
    linarith
  apply invariant_angle V S B hδ hg inv pos _ ⟨x,sx⟩
  intro z
  have eq : B z-((a-b)/2) • V.reflection z=(C-A) z := by
    change C z-t • z-((a-b)/2) • V.reflection z=C z-nominal V a b z
    rw [reflection_tail,nominal_tail]; dsimp [t]; module
  rw [eq]
  exact ((C-A).le_opNorm z).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

private theorem reverse_unit {V : Submodule ℝ (Space (n+1))} {a b δ : ℝ}
    (hb : 0≤b) (hδ : 0≤δ) (hg : 2*δ<a-b) (rank : 0<Module.finrank ℝ V)
    {u : Space (n+1)} (hu : ‖u‖=1) (tail : ‖Vᗮ.starProjection u‖≤sine δ (a-b)) :
    u∈covarianceClass (nominal V a b) 0 δ 1 := by
  let A := nominal V a b
  have hA := nominal_pos V (by linarith : 0≤a) hb
  let F := hA.toLinearMap.isSymmetric
  let nd : Module.finrank ℝ (Space (n+1))=n+1 := finrank_euclideanSpace_fin
  have hf : OrderedFrame A (F.eigenvectorBasis nd) (F.eigenvalues nd) :=
    ⟨(F.eigenvectorBasis nd).orthonormal,F.eigenvalues_antitone nd,F.apply_eigenvectorBasis nd⟩
  have val := cutoff_value V (by linarith : b<a) hb hf 0 rank
  have gp : 0<a-b := by linarith
  rcases hδ.eq_or_lt with rfl|positive
  · have ze : Vᗮ.starProjection u=0 := norm_le_zero_iff.mp (by simpa [sine] using tail)
    apply (rankOne_witness_iff hu).mpr
    refine ⟨A,hA,by simp [A],a,?_,?_⟩
    · rw [nominal_tail,ze,smul_zero,sub_zero]
    · intro x; rw [←val]; exact orderedFrame_rayleigh hA hf x
  have gap (i : Fin (n+1)) : F.eigenvalues nd i=F.eigenvalues nd 0 ∨ a-b≤F.eigenvalues nd 0-F.eigenvalues nd i := by
    rw [val]; rcases nominal_spectrum V hf i with e|e <;> simp [e]
  apply (rankOne_direction_iff hA hf positive hg gap hu).mpr
  let z := Vᗮ.starProjection u
  let d := sine δ (a-b)
  let c := cosine δ (a-b)
  have ⟨d0,dc,sumSq,prod⟩ := half_angle positive.le hg
  change 0≤d at d0; change d<c at dc; change c^2+d^2=1 at sumSq; change (a-b)*c*d=δ at prod
  have qt : ‖z‖^2≤d^2 := pow_le_pow_left₀ (norm_nonneg _) tail 2
  have zinner : ⟪z,u⟫=‖z‖^2 := Vᗮ.re_inner_starProjection_eq_normSq u
  have moment : ⟪A u,u⟫=a-(a-b)*‖z‖^2 := by
    rw [nominal_tail,inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
    rw [←zinner]
  constructor
  · rw [val,moment,←prod]
    nlinarith only [mul_le_mul_of_nonneg_left qt gp.le,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dc.le d0) gp.le]
  · have eq : rankOneResidual A u=(a-b) • (‖z‖^2 • u-z) := by
      rw [rankOneResidual,Submodule.starProjection_orthogonal_val,Submodule.starProjection_unit_singleton ℝ hu,
        real_inner_comm (A u) u,moment,nominal_tail]; dsimp [z]; module
    have half : d^2≤1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr dc.le) (show 0≤c+d by linarith)]
    have sq : ‖‖z‖^2 • u-z‖^2=‖z‖^2*(1-‖z‖^2) := by
      rw [norm_sub_sq_real,real_inner_smul_left,real_inner_comm z u,zinner,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hu,mul_one]
      ring
    apply le_of_sq_le_sq _ positive.le
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos gp,mul_pow,sq,←prod]
    have tailgain : ‖z‖^2*(1-‖z‖^2)≤d^2*(1-d^2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr qt) (show 0≤1-d^2-‖z‖^2 by linarith)]
    have := mul_le_mul_of_nonneg_left tailgain (sq_nonneg (a-b))
    rw [show 1-d^2=c^2 by linarith] at this
    nlinarith only [this]

/-- Every retained rank up to dim V gives exactly the same double cone. The
formula allows zero perturbation and includes the state at the origin. -/
theorem compatible_states (V : Submodule ℝ (Space (n+1))) {a b δ M : ℝ}
    (hb : 0≤b) (hδ : 0≤δ) (hg : 2*δ<a-b) (k : Fin (n+1))
    (rank : k.val<Module.finrank ℝ V) :
    covarianceClass (nominal V a b) k δ M=
      {x | ‖x‖≤M ∧ ‖Vᗮ.starProjection x‖≤sine δ (a-b)*‖x‖} := by
  ext x; constructor
  · intro hx; exact ⟨hx.1,forward hb hδ hg k rank hx⟩
  rintro ⟨hn,hq⟩
  by_cases hx : x=0
  · subst x; exact zero_mem_covarianceClass (nominal_pos V (by linarith) hb) hδ (by simpa using hn)
  have xp : 0<‖x‖ := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have un : ‖u‖=1 := by simp [u,norm_smul,xp.ne']
  have uq : ‖Vᗮ.starProjection u‖≤sine δ (a-b) := by
    change ‖Vᗮ.starProjection (‖x‖⁻¹ • x)‖≤_
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),←div_eq_inv_mul,div_le_iff₀ xp]
    exact hq
  have state := reverse_unit hb hδ hg (lt_of_le_of_lt (Nat.zero_le _) rank) un uq
  have rep : ‖x‖ • u=x := smul_inv_smul₀ xp.ne' x
  have amp : ‖‖x‖ • u‖≤M := by rw [rep]; exact hn
  have up := covarianceClass_rescale state (c:=‖x‖) (N:=M) amp
  rw [rep] at up
  obtain ⟨hm,C,hC,hd,w,c,hw,ho⟩ := up
  exact ⟨hm,C,hC,hd,w,c,hw,fun i hi => ho i ((Fin.zero_le k).trans_lt hi)⟩
end Paper.TwoLevel
