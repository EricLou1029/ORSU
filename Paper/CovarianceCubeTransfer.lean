import Paper.CubeRescaling
import Paper.CauchyCubeTransfer
import Paper.SpectralPrices

/-! Transfer through the genuine rescaled covariance class of Proposition 11.2. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice SpectralRecovery ExactLifts Threshold RescaledTail Real
open scoped Pointwise
variable {n r s t d : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem covariance_cube_of_projection (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0<δ) (hm : 0<M) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (j₀ : Fin t) :
    let e := frameSplit hf.1 idx
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let B := Threshold.cauchy g α
    let Q₀ := ((WithLp.linearEquiv 2 ℝ (Vec t)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (rescale e ι g δ M)
    ∀ P : Space t →L[ℝ] Space d, ‖P‖≤1/256 →
      cube d (13/256)⊆P '' schurPrior B → P '' schurPrior B⊆cube d (259/256) →
      let Q := (128/259 : ℝ) • P.comp Q₀
      ‖Q‖≤‖Q₀‖/518 ∧ cube d cubeConstant ⊆ Q '' covarianceClass A k δ M ∧
        Q '' covarianceClass A k δ M ⊆ cube d 1 := by
  intro e g α B Q₀ P hp lo hi
  obtain ⟨m,_,small⟩ := Finset.exists_min_image Finset.univ g (show Finset.univ.Nonempty from ⟨j₀,Finset.mem_univ _⟩)
  obtain ⟨st,incl,excl⟩ := rescaled_tail_image hA hf k idx hh ht hd hm ι deep m (fun j => small j (Finset.mem_univ _))
  let scale := (√(1+(δ/g m)^2))⁻¹
  apply covariance_cube_unit Q₀ (scale:=scale) st _ _ P hp lo hi
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,eq⟩ := incl (Set.smul_mem_smul_set (a:=scale) (show z.ofLp∈schurBody B from hz))
    exact ⟨x,hx,WithLp.ofLp_injective _ eq⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,eq⟩ := excl (mem_image_of_mem _ hx)
    refine ⟨WithLp.toLp 2 z,hz,WithLp.ofLp_injective _ eq⟩

theorem actual_cube_of_midpoints (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    (δ M : ℝ) (ι : Fin t ↪ Fin s) (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ)
    (P : Space (2^(128*2^d)-1) →L[ℝ] Space d) (mid : midpointBounds P) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let q := modelParameter δ M (Threshold.cauchy g α)
    128*(2:ℝ)^d+6≤q → ∃ Q : Space n →L[ℝ] Space d,
      cube d cubeConstant ⊆ Q '' covarianceClass A k δ M ∧ Q '' covarianceClass A k δ M ⊆ cube d 1 := by
  intro g α q large
  have valid : 0<δ ∧ 0<M ∧ 0<t := by
    by_contra no
    have one : q=1 := if_neg no
    rw [one] at large
    linarith [show (0:ℝ)<2^d by positivity]
  let j₀ : Fin t := ⟨0,valid.2.2⟩
  have gp (j) : 0<g j := by
    dsimp [g]; linarith [(deep (ι j)).mp (mem_range_self j),valid.1]
  have nonneg (i) : 0≤α i := sub_nonneg.mpr (hf.2.1 (hh i))
  obtain ⟨i₀,hz⟩ : ∃ i, α i=0 := by
    obtain ⟨x,hx⟩ := idx.surjective k
    rcases x with i|j
    · exact ⟨i,by simp [α,hx]⟩
    · exact False.elim ((ht j).ne hx.symm)
  have qeq : q=‖schurMultiplier (Threshold.cauchy g α)‖ := if_pos valid
  have rows := enough_levels g α gp nonneg j₀ i₀ hz (128*2^d) (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,qeq] using large)
  obtain ⟨F,hfF,lo,hi⟩ := cauchy_cube_projection_of_midpoints g α gp nonneg i₀ hz rows P mid
  obtain ⟨_,lower,upper⟩ := covariance_cube_of_projection hA hf k idx hh ht valid.1 valid.2.1 ι deep j₀ F hfF lo hi
  exact ⟨_,lower,upper⟩
end Paper.CubeRecovery
