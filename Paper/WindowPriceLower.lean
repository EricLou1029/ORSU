import Paper.NormalizedCubeLower
import Paper.WindowCubeTransfer

/-! The lower recovery-price estimate from the triangular midpoint directions. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice SpectralRecovery ExactLifts Threshold Real
open scoped Pointwise ENNReal
variable {n r s t w m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

def lowerConstant := cubeConstant/(4*√(8*π))

theorem lowerConstant_pos : 0<lowerConstant := div_pos (by linarith [cubeConstant_gt]) (by positivity)

theorem normalized_lower_of_midpoints
    (midpoints : ∀ d : ℕ, ∃ P : Space (2^(128*2^d)-1) →L[ℝ] Space d, midpointBounds P)
    (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M η : ℝ} (hd : 0≤δ) (hm : 0≤M) (he : 0≤η) (hp : 0<p) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (ρ : Fin w ↪ Fin t)
    (window : 0<η → η<1 → ∀ j, j∈range ρ ↔ a k-a (idx (.inr (ι j)))≤δ*(1+η⁻¹)) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let B := cauchy g α
    let q := if η=0 then modelParameter δ M B else if 1≤η then 1 else modelParameter δ M (B.submatrix ρ id)
    let K := covarianceClass A k δ M
    ENNReal.ofReal (lowerConstant*√(min (min (p:ℝ) (1+log ((m:ℝ)+1))) (growth q))) ≤ normalizedPrice m p K (η*M) := by
  intro g α B q K
  obtain ⟨i₀,zero⟩ : ∃ i, α i=0 := by
    obtain ⟨z,eq⟩ := idx.surjective k; rcases z with i|j
    · exact ⟨i,by simp [α,eq]⟩
    · exact False.elim ((ht j).ne eq.symm)
  have gp (j) : 0<g j := by dsimp [g]; linarith [(deep (ι j)).mp (mem_range_self j)]
  have apos (i) : 0≤α i := sub_nonneg.mpr (hf.2.1 (hh i))
  have ones (j) : B j i₀=1 := by simp [B,Threshold.cauchy,zero,(gp j).ne']
  have qge {u : ℕ} (D : Mat u r) (column : ∀ j,D j i₀=1) : 1≤modelParameter δ M D := by
    unfold modelParameter; split_ifs with vld
    · exact one_le_multiplier D i₀ column ⟨0,vld.2.2⟩
    · exact le_rfl
  have q1 : 1≤q := by
    dsimp only [q]; split_ifs
    · exact qge B ones
    · exact le_rfl
    · exact qge _ (fun j => ones (ρ j))
  apply normalized_dimension_lower covarianceClass_compact (by linarith [cubeConstant_gt]) cubeConstant_le_one hp q1 (mul_nonneg he hm)
  intro d _ large
  obtain ⟨P,mid⟩ := midpoints d
  by_cases z : η=0
  · have eq : q=modelParameter δ M B := if_pos z
    obtain ⟨Q,low,up⟩ := actual_cube_of_midpoints hA hf k idx hh ht δ M ι deep P mid (eq ▸ large)
    exact ⟨Q,low,up,by simp [z]⟩
  have eb : η<1 := by
    by_contra! high
    have eq : q=1 := by simp [q,z,high]
    rw [eq] at large
    linarith [show (0:ℝ)<2^d by positivity]
  have ep := lt_of_le_of_ne he (Ne.symm z)
  let W := B.submatrix ρ id
  have qe : q=modelParameter δ M W := by simp [q,z,not_le.mpr eb,W]
  have valid : 0<δ ∧ 0<M ∧ 0<w := by
    by_contra invalid
    rw [qe,show modelParameter δ M W=1 from if_neg invalid] at large
    linarith [show (0:ℝ)<2^d by positivity]
  have qq : q=‖schurMultiplier W‖ := qe.trans (if_pos valid)
  let j₀ : Fin w := ⟨0,valid.2.2⟩
  have rows := enough_levels (g ∘ ρ) α (fun j => gp (ρ j)) apos j₀ i₀ zero (128*2^d) (by
    change ((_ : ℕ):ℝ)+6≤‖schurMultiplier W‖
    rw [←qq]; simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using large)
  obtain ⟨F,bF,inF,outF⟩ := cauchy_cube_projection_of_midpoints (g ∘ ρ) α (fun j => gp (ρ j)) apos i₀ zero rows P mid
  obtain ⟨inside,outside,_,bound⟩ := covariance_window_of_projection hA hf k idx hh ht valid.1 valid.2.1 ι deep ρ j₀
    ep (fun j => (window ep eb (ρ j)).mp (mem_range_self j)) F bF inF outF
  exact ⟨_,inside,outside,bound.trans (by linarith)⟩

theorem normalized_rankFree_of_fixed (K : Set (Space n)) (p : ℕ) (ε q : ℝ)
    (h : ∀ m : ℕ, ENNReal.ofReal (lowerConstant*√(min (min (p:ℝ) (1+log ((m:ℝ)+1))) (growth q))) ≤ normalizedPrice m p K ε) :
    ENNReal.ofReal (lowerConstant*√(min (p:ℝ) (growth q))) ≤ ⨆ m : ℕ, normalizedPrice m p K ε := by
  let m := ⌈exp (p:ℝ)⌉₊+2
  have e : exp (p:ℝ)≤(m:ℝ)+1 := by dsimp [m]; push_cast; linarith [Nat.le_ceil (exp (p:ℝ))]
  have l := log_le_log (exp_pos (p:ℝ)) e
  rw [log_exp] at l
  have z := h m; rw [min_eq_left (show (p:ℝ)≤1+log ((m:ℝ)+1) by linarith)] at z
  exact z.trans (le_iSup (fun i => normalizedPrice i p K ε) m)
end Paper.CubeRecovery
