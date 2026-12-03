import Paper.SpectralPrior
import Paper.RecoveryTransfer

/-! The spectral recovery guarantee for the model, with its explicit decoder. -/
noncomputable section
namespace Paper.SpectralRecovery
open Set ScalarPrice ExactLifts GaussianClip Moment Target DeepOuter JointOuter PaperGeometry
open scoped Pointwise
variable {n r s t m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

/-- The actual optimal multiplier formulas, using kernel coordinates at zero noise. -/
def optimalDecoder (J : Space n →L[ℝ] Space t) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space p) (S : Set (Space t)) (M ε : ℝ) (L : Space m →L[ℝ] Space p) : Prop :=
  let B := coordinateSquares S
  let opt := primalOpt J O T B M ε
  let N := kernelCoordinates O
  if ε=0 then ∃ z, reducedFeasible N J T z ∧ reducedCost B M z=opt ∧
    L=compressedDecoder N.toContinuousLinearMap (priorOperator J (noNoise z)) O T
  else ∃ z, dualFeasible J O T z ∧ dualValue B M ε z=opt ∧
    L=Ellipsoid.quadraticDecoder (priorOperator J z) O T z.2.1

/-- Corollary 10.2 for every optimal multiplier decoder, including the reduced
dual decoder at zero noise. The existence clause records attainment. -/
theorem corollary_10_2_all (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (hε : 0≤ε) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (j₀ : Fin t)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let e := frameSplit hf.1 idx
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let B := Threshold.cauchy g α
    let S := schurPrior B
    let J := features e ι g δ M
    let K := covarianceClass A k δ M
    let κ := 2*Real.sqrt 5
    let b := κ*Real.sqrt ((if ε=0 then 1 else 2)+(psi ‖Threshold.schurMultiplier B‖)^2)
    (∃ L, optimalDecoder J O T S M ε L) ∧
      (∀ L, optimalDecoder J O T S M ε L →
        VectorRisk.bounds K O T ε L (b*VectorRisk.risk K O T (ε/κ))) ∧
      b*VectorRisk.risk K O T (ε/κ) ≤ b*VectorRisk.risk K O T ε := by
  intro e g α B S J K κ b
  obtain ⟨i₀,zero⟩ : ∃ i, α i=0 := by
    obtain ⟨z,hz⟩ := idx.surjective k
    rcases z with i|j
    · exact ⟨i,by simp [α,hz]⟩
    · exact False.elim ((ne_of_lt (ht j)) hz.symm)
  have gp (j) : 0<g j := by dsimp [g]; linarith [(deep (ι j)).mp (mem_range_self j)]
  have nonneg (i) : 0≤α i := sub_nonneg.mpr (hf.2.1 (hh i))
  have ones (j) : B j i₀=1 := by change g j/(g j+α i₀)=1; rw [zero,add_zero,div_self (gp j).ne']
  obtain ⟨cp,cv,sy,ne,so,sc⟩ := schurPrior_geometry B i₀ ones
  obtain ⟨_,_,_,_,_,_,hull,inc,_⟩ := deep_outer_body hA hf k idx hh ht hd hm
  rw [body_features hf k idx hh hd hm ι deep] at hull inc
  obtain ⟨_,pos,zer,comp⟩ := theorem_10_1 J O T cp cv sy ne so sc hm hε
  have hκ : 1≤κ := by dsimp [κ]; nlinarith [Real.sqrt_nonneg 5,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  let opt := primalOpt J O T (coordinateSquares S) M ε
  have cert : Real.sqrt opt ≤ b*VectorRisk.risk K O T (ε/κ) :=
    comp K κ _ covarianceClass_compact ⟨0,zero_mem_covarianceClass hA hd.le hm.le⟩ hκ
      (schurPrior_gaussian g α gp nonneg j₀ i₀ zero) hull inc
  constructor
  · by_cases z : ε=0
    · obtain ⟨w,hw,eq⟩ := (zer z).2.1.1
      exact ⟨_, by simpa only [optimalDecoder,if_pos z] using ⟨w,hw,eq,rfl⟩⟩
    · obtain ⟨w,hw,eq⟩ := (pos (lt_of_le_of_ne hε (Ne.symm z))).1.1
      exact ⟨_, by simpa only [optimalDecoder,if_neg z] using ⟨w,hw,eq,rfl⟩⟩
  constructor
  · intro L hL
    have bd : VectorRisk.bounds {x | ‖x‖≤M ∧ J x∈S} O T ε L (Real.sqrt opt) := by
      by_cases z : ε=0
      · simp only [optimalDecoder,if_pos z] at hL
        obtain ⟨w,hw,eq,rfl⟩ := hL
        exact (zer z).2.2 w hw eq
      · simp only [optimalDecoder,if_neg z] at hL
        obtain ⟨w,hw,eq,rfl⟩ := hL
        exact (pos (lt_of_le_of_ne hε (Ne.symm z))).2 w hw eq
    exact ⟨bd.1.trans cert, fun x hx y hy =>
      (bd.2 x (hull (subset_convexHull ℝ K hx)) y hy).trans cert⟩
  · have hmono := VectorRisk.risk_mono covarianceClass_compact (Subset.rfl (s:=K)) O T (div_le_self hε hκ)
    exact mul_le_mul_of_nonneg_left hmono (mul_nonneg (zero_le_one.trans hκ) (Real.sqrt_nonneg _))

/-- An attaining decoder with the spectral guarantee of Corollary 10.2. -/
theorem corollary_10_2 (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (hε : 0≤ε) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (j₀ : Fin t)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let e := frameSplit hf.1 idx
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let B := Threshold.cauchy g α
    let S := schurPrior B
    let J := features e ι g δ M
    let K := covarianceClass A k δ M
    let κ := 2*Real.sqrt 5
    let b := κ*Real.sqrt ((if ε=0 then 1 else 2)+(psi ‖Threshold.schurMultiplier B‖)^2)
    ∃ L : Space m →L[ℝ] Space p, optimalDecoder J O T S M ε L ∧
      VectorRisk.bounds K O T ε L (b*VectorRisk.risk K O T (ε/κ)) ∧
      b*VectorRisk.risk K O T (ε/κ) ≤ b*VectorRisk.risk K O T ε := by
  obtain ⟨⟨L,hL⟩,all,le⟩ := corollary_10_2_all hA hf k idx hh ht hd hm hε ι deep j₀ O T
  exact ⟨L,hL,all L hL,le⟩
end Paper.SpectralRecovery
