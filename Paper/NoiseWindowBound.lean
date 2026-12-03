import Paper.NoiseWindowFeatures
import Paper.NoiseWindowTransfer
import Paper.SpectralPrices

/-! The spectral window bound for a fixed covariance model with positive noise. -/
noncomputable section
namespace Paper.NoiseWindow
open Set ScalarPrice VectorRisk Threshold SpectralRecovery GaussianClip DeepOuter ExactLifts Moment
open scoped RealInnerProductSpace Pointwise
variable {n r s t w m p : ℕ} {v : Fin n → Space n} {a : Fin n → ℝ} {A : Endom n}

private theorem partition (P : Fin n → Prop) : ∃ u z, ∃ W : Fin u ⊕ Fin z ≃ Fin n,
    ∀ i, i∈range (fun j => W (.inl j)) ↔ P i := by
  classical
  let U := {i // P i}
  let Z := {i // ¬P i}
  let W := ((Fintype.equivFin U).symm.sumCongr (Fintype.equivFin Z).symm).trans (Equiv.sumCompl P)
  refine ⟨_,_,W,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨j,rfl⟩; exact ((Fintype.equivFin U).symm j).property
  · intro h; refine ⟨Fintype.equivFin U ⟨i,h⟩,?_⟩
    change ((Fintype.equivFin U).symm (Fintype.equivFin U ⟨i,h⟩)).val=i
    simp

theorem window_risk (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i,idx (.inl i)≤k) (ht : ∀ j,k < idx (.inr j))
    {δ M η : ℝ} (hd : 0<δ) (hm : 0<M) (hp : 0<η)
    (ι : Fin t ↪ Fin s) (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ)
    (ρ : Fin w ↪ Fin t) (window : ∀ j, j∈range ρ ↔ a k-a (idx (.inr (ι j))) ≤ δ*(1+η⁻¹))
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) (onorm : ‖O‖≤1) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let q := modelParameter δ M (cauchy (g ∘ ρ) α)
    let K := covarianceClass A k δ M
    linearRisk K O T (η*M) ≤ (2*Real.sqrt 5*Real.sqrt (2+(psi q)^2)+1)*risk K O T (η*M) := by
  classical
  intro g α q K
  obtain ⟨u,z,W,hW⟩ := partition (fun i => a k-δ*(1+η⁻¹)≤a i)
  let e := frameSplit hf.1 idx
  let P := projection (frameSplit hf.1 W)
  let B := cauchy (g ∘ ρ) α
  let S := schurPrior B
  let J := features e (ρ.trans ι) (g ∘ ρ) δ M
  obtain ⟨i₀,zero⟩ : ∃ i, α i=0 := by
    obtain ⟨j,h⟩ := idx.surjective k
    cases j with
    | inl i => exact ⟨i,by simp [α,h]⟩
    | inr j => exact ((ht j).ne' h).elim
  have gp (j) : 0<g j := by dsimp [g]; linarith [(deep (ι j)).mp (mem_range_self j)]
  have one (j) : B j i₀=1 := by
    change g (ρ j)/(g (ρ j)+α i₀)=1; rw [zero,add_zero,div_self (gp _).ne']
  obtain ⟨cp,cv,sy,inter,so,sq⟩ := schurPrior_geometry B i₀ one
  have gauss : gaussianGaugeBound S (psi q) := by
    by_cases hw : 0<w
    · have eq : q=‖schurMultiplier B‖ := by simp [q,modelParameter,hd,hm,hw,B]
      rw [eq]; exact schurPrior_gaussian _ _ (fun j => gp (ρ j)) (fun i => sub_nonneg.mpr (hf.2.1 (hh i))) ⟨0,hw⟩ i₀ zero
    · have h : w=0 := Nat.eq_zero_of_not_pos hw
      subst w
      intro μ hμ _
      have allz (x : Space 0) : gauge S x=0 := by rw [Subsingleton.elim x 0,gauge_zero]
      simp [allz]
  have rel j : j∈range ρ ↔ idx (.inr (ι j))∈range (fun l => W (.inl l)) := by
    rw [window,hW]; constructor <;> intro h <;> linarith
  obtain ⟨_,_,_,_,_,_,hull,inner,_⟩ := deep_outer_body hA hf k idx hh ht hd hm
  rw [body_features hf k idx hh hd hm ι deep] at hull inner
  apply projected_recovery covarianceClass_compact ⟨0,zero_mem_covarianceClass hA hd.le hm.le⟩ P J O T cp cv sy inter so sq gauss hm
    (mul_pos hp hm) (by nlinarith [Real.sqrt_nonneg 5,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)])
  · intro x hx
    obtain ⟨norm,mem⟩ := hull (subset_convexHull ℝ K hx)
    exact ⟨norm,(restricted_features hf.1 idx ι ρ W rel g α δ M x).1 mem⟩
  · intro x norm mem
    exact inner ⟨(norm_project _ x).trans norm,(restricted_features hf.1 idx ι ρ W rel g α δ M x).2.mp mem⟩
  · exact fun x hx => spectral_reflection hf W hx
  · intro x hx
    have far (j) : a (W (.inr j)) ≤ a k-δ*(1+η⁻¹) := by
      apply le_of_lt; apply lt_of_not_ge; intro hi
      obtain ⟨i,h⟩ := (hW _).mpr hi; cases W.injective h
    exact (O.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) onorm).trans (tail_window hf k W hd hp far hx))
end Paper.NoiseWindow
