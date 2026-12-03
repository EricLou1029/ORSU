import Paper.CauchyMoment

/-! The exact linear features of the deep-tail envelope, in the model eigenbasis. -/
noncomputable section
namespace Paper.SpectralRecovery
open Set ScalarPrice ExactLifts GaussianClip Moment Target DeepOuter JointOuter PaperGeometry RescaledTail
open scoped Pointwise
variable {n r s t : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

def features (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s)) (ι : Fin t ↪ Fin s)
    (g : Vec t) (δ M : ℝ) : Space n →L[ℝ] Space t :=
  ((WithLp.linearEquiv 2 ℝ (Vec t)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((2:ℝ)⁻¹ • rescale e ι g δ M)

theorem body_features (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (_hh : ∀ i, idx (.inl i)≤k)
    {δ M : ℝ} (hd : 0<δ) (hm : 0<M) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) :
    let e := frameSplit hf.1 idx
    let h := fun i : Fin r => a (idx (.inl i))
    let l := fun j : Fin s => a (idx (.inr j))
    let g := fun j => a k-l (ι j)
    let α := fun i => h i-a k
    let B := Threshold.cauchy g α
    body e h l (a k-2*δ) δ M = {x | ‖x‖≤M ∧ features e ι g δ M x ∈ schurPrior B} := by
  intro e h l g α B
  let D : Mat t r := fun j i => (h i-l (ι j))⁻¹
  have low j := (deep (ι j)).mp (mem_range_self j)
  have pos (j) : 0<g j := by dsimp [g,l]; linarith [low j]
  have Bform (j i) : B j i=g j*D j i := by
    change g j/(g j+α i)=g j*(h i-l (ι j))⁻¹
    rw [div_eq_mul_inv,show g j+α i=h i-l (ι j) by dsimp [g,α,h,l]; ring]
  have Dform (j i) : (g j)⁻¹*B j i=D j i := by rw [Bform,inv_mul_cancel_left₀ (pos j).ne']
  ext x
  rw [pure_body_coordinates e h l _ ι deep hd hm]
  change (_ ∧ _ ∈ (2*δ*M) • schurBody D) ↔ _ ∧ _ ∈ schurPrior B
  apply and_congr_right; intro _
  let w := (features e ι g δ M x).ofLp
  have wf (j) : w j=2⁻¹*(g j/(δ*M)*(e x).snd (ι j)) := rfl
  constructor
  · rintro ⟨z,hz,eq⟩
    have mem : (fun j => g j*z j)∈schurBody B := by simpa only [←Bform] using row_scale D g hz
    change w ∈ schurBody B
    convert mem using 1
    funext j
    have he := congrFun eq j; change (2*δ*M)*z j=(e x).snd (ι j) at he
    rw [wf,←he]; field_simp
  · intro hw
    have mem := row_scale B (fun j => (g j)⁻¹) (show w∈schurBody B from hw)
    simp only [Dform] at mem
    refine ⟨_,mem,?_⟩
    funext j
    change 2*δ*M*((g j)⁻¹*w j)=(e x).snd (ι j)
    rw [wf]; field_simp [(pos j).ne']
end Paper.SpectralRecovery
