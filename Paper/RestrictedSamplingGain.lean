import Paper.FullState
import Paper.Spectrum

/-! The two nested attained minima for the sampling gain in Proposition 3.3. -/
noncomputable section
namespace Paper
open Set Metric ScalarPrice
open scoped RealInnerProductSpace
variable {n m : ℕ} {A : Endom n}

/-- Least singular value on a subspace, defined using the unit sphere as in the source. -/
def subspaceSampling (V : Submodule ℝ (Space n)) (O : Space n →L[ℝ] Space m) :=
  sInf ((fun x => ‖O x‖) '' {x : Space n | x∈V ∧ ‖x‖=1})

theorem restricted_sampling_minimum (k : Fin n) (v : Fin n → Space n) (hv : Orthonormal ℝ v)
    (O : Space n →L[ℝ] Space m) :
    IsLeast ((fun x => ‖O x‖) '' {x : Space n | x∈leadingSpan v k ∧ ‖x‖=1})
      (subspaceSampling (leadingSpan v k) O) := by
  let U := {x : Space n | x∈leadingSpan v k ∧ ‖x‖=1}
  have hc : IsCompact U := (isCompact_sphere (0:Space n) 1).of_isClosed_subset
    ((leadingSpan v k).closed_of_finiteDimensional.inter (isClosed_eq continuous_norm continuous_const))
    (fun x hx => by simpa [mem_sphere] using hx.2)
  have hn : U.Nonempty := ⟨v k,Submodule.subset_span ⟨k,Set.mem_Iic.mpr le_rfl,rfl⟩,hv.norm_eq_one k⟩
  have hd := hc.image O.continuous.norm
  exact ⟨hd.sInf_mem (hn.image _),fun x hx=>csInf_le hd.bddBelow hx⟩

private def unitData (A : Endom n) (k : Fin n) (δ M : ℝ) : Set (Space n) :=
  {x | ‖x‖=1 ∧ M • x∈covarianceClass A k δ M}

private theorem global_minimum (hA : A.IsPositive) (k : Fin n) {δ M : ℝ} (hd : 0≤δ) (hm : 0<M)
    (O : Space n →L[ℝ] Space m) :
    IsLeast ((fun u=>‖O u‖) '' unitData A k δ M) (samplingGain (covarianceClass A k δ M) O M) := by
  let U := unitData A k δ M
  let D := (fun x : Space n => ‖O x‖) '' U
  change IsLeast D (sInf D)
  have ck : IsCompact (covarianceClass A k δ M) := covarianceClass_compact
  have ceq : U=sphere 0 1 ∩ (fun u : Space n=>M • u) ⁻¹' covarianceClass A k δ M := by
    ext u
    change (‖u‖=1 ∧ _) ↔ u∈sphere 0 1 ∧ _
    simp
  have cu : IsCompact U := by
    rw [ceq]
    apply (isCompact_sphere (0:Space n) 1).inter_right
    have cont : Continuous (fun u : Space n => M • u) := by fun_prop
    exact IsClosed.preimage (f:=fun u : Space n=>M • u) cont ck.isClosed
  have cd : IsCompact D := cu.image O.continuous.norm
  obtain ⟨x,hx,nx⟩ := covarianceClass_boundary_nonempty (k:=k) hA hd hm.le
  have un : U.Nonempty := ⟨M⁻¹ • x,by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hm,nx,hm.ne'],by simpa [smul_smul,hm.ne'] using hx⟩
  have dn : D.Nonempty := un.image (fun x : Space n => ‖O x‖)
  exact ⟨cd.sInf_mem dn,fun _ hx=>csInf_le cd.bddBelow hx⟩

private theorem frame_in_unitData {C : Endom n} (hp : C.IsPositive) {δ M : ℝ} (close : ‖C-A‖≤δ)
    (hm : 0<M) {v : Fin n → Space n} {a : Fin n → ℝ} (hf : OrderedFrame C v a) {k : Fin n}
    (y : Space n) (hy : y∈leadingSpan v k) (ny : ‖y‖=1) : y∈unitData A k δ M := by
  refine ⟨ny,?_,C,hp,close,v,a,hf,?_⟩
  · simp [norm_smul,Real.norm_eq_abs,abs_of_pos hm,ny]
  · exact (mem_leadingSpan_iff hf.1 k _).mp ((leadingSpan v k).smul_mem M hy)

theorem covariance_sampling_minimum (hA : A.IsPositive) (k : Fin n) {δ M : ℝ} (hd : 0≤δ) (hm : 0<M)
    (O : Space n →L[ℝ] Space m) :
    IsLeast {l : ℝ | ∃ C : Endom n,C.IsPositive ∧ ‖C-A‖≤δ ∧
      ∃ (v : Fin n → Space n) (a : Fin n → ℝ), OrderedFrame C v a ∧ subspaceSampling (leadingSpan v k) O=l}
      (samplingGain (covarianceClass A k δ M) O M) := by
  have g := global_minimum hA k hd hm O
  have low {C : Endom n} (hp : C.IsPositive) (close : ‖C-A‖≤δ) {v : Fin n → Space n} {a : Fin n → ℝ}
      (hf : OrderedFrame C v a) : samplingGain (covarianceClass A k δ M) O M≤subspaceSampling (leadingSpan v k) O := by
    obtain ⟨y,⟨hy,ny⟩,eq⟩ := (restricted_sampling_minimum k v hf.1 O).1
    exact g.2 ⟨y,frame_in_unitData hp close hm hf y hy ny,eq⟩
  constructor
  · obtain ⟨x,hx,eq⟩ := g.1
    obtain ⟨unit,hK⟩ := hx
    obtain ⟨_,C,hp,close,v,a,hf,head⟩ := hK
    have hy : x∈leadingSpan v k := by
      have h := (leadingSpan v k).smul_mem M⁻¹ ((mem_leadingSpan_iff hf.1 k _).mpr head)
      simpa [smul_smul,hm.ne'] using h
    exact ⟨C,hp,close,v,a,hf,((restricted_sampling_minimum k v hf.1 O).2 ⟨x,⟨hy,unit⟩,eq⟩).antisymm (low hp close hf)⟩
  · rintro l ⟨C,hp,close,v,a,hf,rfl⟩
    exact low hp close hf

/-- For each fixed compatible covariance the inner minimum over its tied leading
subspaces is also attained, and the outer minimum is attained over covariances. -/
theorem covariance_sampling_nested (hA : A.IsPositive) (k : Fin n) {δ M : ℝ} (hd : 0≤δ) (hm : 0<M)
    (O : Space n →L[ℝ] Space m) :
    let atCov := fun C : Endom n => samplingGain (covarianceClass C k 0 M) O M
    (∀ C : Endom n, C.IsPositive → IsLeast {l : ℝ | ∃ (v : Fin n → Space n) (a : Fin n → ℝ),
      OrderedFrame C v a ∧ subspaceSampling (leadingSpan v k) O=l} (atCov C)) ∧
    IsLeast (atCov '' {C : Endom n | C.IsPositive ∧ ‖C-A‖≤δ}) (samplingGain (covarianceClass A k δ M) O M) := by
  intro atCov
  have inside (C : Endom n) (hp : C.IsPositive) : IsLeast {l : ℝ | ∃ (v : Fin n → Space n) (a : Fin n → ℝ),
      OrderedFrame C v a ∧ subspaceSampling (leadingSpan v k) O=l} (atCov C) := by
    have h := covariance_sampling_minimum hp k (le_refl (0:ℝ)) hm O
    constructor
    · obtain ⟨B,_,d,v,a,hf,eq⟩ := h.1
      have e : B=C := sub_eq_zero.mp (norm_le_zero_iff.mp d)
      exact ⟨v,a,e ▸ hf,eq⟩
    · rintro l ⟨v,a,hf,eq⟩
      exact h.2 ⟨C,hp,by simp,v,a,hf,eq⟩
  have all := covariance_sampling_minimum hA k hd hm O
  refine ⟨inside,?_,?_⟩
  · obtain ⟨C,hp,d,v,a,hf,eq⟩ := all.1
    obtain ⟨w,b,hw,eb⟩ := (inside C hp).1
    exact ⟨C,⟨hp,d⟩,((inside C hp).2 ⟨v,a,hf,eq⟩).antisymm (all.2 ⟨C,hp,d,w,b,hw,eb⟩)⟩
  · rintro l ⟨C,⟨hp,d⟩,rfl⟩
    obtain ⟨w,b,hw,eb⟩ := (inside C hp).1
    exact all.2 ⟨C,hp,d,w,b,hw,eb⟩
end Paper
