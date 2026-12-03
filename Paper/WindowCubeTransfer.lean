import Paper.CovarianceCubeTransfer

/-! Restricting rescaled spectral features to the prescribed noise window. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice SpectralRecovery ExactLifts Threshold RescaledTail Real PaperGeometry
open scoped Pointwise
variable {n r s t w d : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

def windowFeatures (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s)) (ι : Fin t ↪ Fin s)
    (ρ : Fin w ↪ Fin t) (g : Vec t) (δ M : ℝ) : Space n →L[ℝ] Space w :=
  ((WithLp.linearEquiv 2 ℝ (Vec w)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (rescale e (ρ.trans ι) (g ∘ ρ) δ M)

theorem windowFeatures_bound (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s)) (ι : Fin t ↪ Fin s)
    (ρ : Fin w ↪ Fin t) (g : Vec t) {δ M G : ℝ} (hd : 0<δ) (hm : 0<M) (hG : 0≤G)
    (pos : ∀ j, 0≤g (ρ j)) (budget : ∀ j, g (ρ j)≤G) :
    ‖windowFeatures e ι ρ g δ M‖≤G/(δ*M) := by
  let b := G/(δ*M)
  have bn : 0≤b := div_nonneg hG (mul_pos hd hm).le
  apply ContinuousLinearMap.opNorm_le_bound _ bn
  intro x
  have snd := ((WithLp.norm_snd_le (Space r) (e x)).trans_eq (e.norm_map x))
  have le (j : Fin w) : (g (ρ j)/(δ*M))^2 ≤ b^2 := (sq_le_sq₀ (div_nonneg (pos j) (mul_pos hd hm).le) bn).mpr
    (div_le_div_of_nonneg_right (budget j) (mul_pos hd hm).le)
  have slice : ∑ j : Fin w, ((e x).snd (ι (ρ j)))^2 ≤ ‖(e x).snd‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ j, ((e x).snd ((ρ.trans ι) j))^2 ≤ _
    rw [←Finset.sum_map (f:=fun j => ((e x).snd j)^2) Finset.univ (ρ.trans ι)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  apply le_of_sq_le_sq _ (mul_nonneg bn (norm_nonneg _))
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow]
  calc _ ≤ ∑ j : Fin w, b^2*((e x).snd (ι (ρ j)))^2 := by
          apply Finset.sum_le_sum; intro j _
          change (g (ρ j)/(δ*M)*(e x).snd (ι (ρ j)))^2 ≤ _
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le j) (sq_nonneg _)
       _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                     (slice.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr snd)) (sq_nonneg _)

theorem covariance_window_of_projection (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0<δ) (hm : 0<M) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (ρ : Fin w ↪ Fin t) (j₀ : Fin w)
    {η : ℝ} (hη : 0<η) (window : ∀ j, a k-a (idx (.inr (ι (ρ j))))≤δ*(1+η⁻¹)) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let B := Threshold.cauchy g α
    let W := B.submatrix ρ id
    let Q₀ := windowFeatures (frameSplit hf.1 idx) ι ρ g δ M
    ∀ P : Space w →L[ℝ] Space d, ‖P‖≤1/256 →
      cube d (13/256)⊆P '' schurPrior W → P '' schurPrior W⊆cube d (259/256) →
      let Q := (128/259:ℝ) • P.comp Q₀
      cube d cubeConstant⊆Q '' covarianceClass A k δ M ∧ Q '' covarianceClass A k δ M⊆cube d 1 ∧
      ‖Q‖ ≤ (1+η⁻¹)/(518*M) ∧ (η*M)*‖Q‖≤(1+η)/518 := by
  intro g α B W Q₀ P hp low up Q
  obtain ⟨j,_,small⟩ := Finset.exists_min_image Finset.univ g ⟨ρ j₀,Finset.mem_univ _⟩
  obtain ⟨st,inc,out⟩ := rescaled_tail_image hA hf k idx hh ht hd hm ι deep j (fun j => small _ (Finset.mem_univ j))
  let scale := (√(1+(δ/g j)^2))⁻¹
  have hi : scale • schurPrior W ⊆ Q₀ '' covarianceClass A k δ M := by
    rintro _ ⟨z,hz,rfl⟩
    have big := (row_restrict_iff B ρ z.ofLp).mp hz
    obtain ⟨x,hx,eq⟩ := inc (Set.smul_mem_smul_set (a:=scale) big)
    refine ⟨x,hx,?_⟩
    ext j
    have co := congrFun eq (ρ j)
    change _ = scale*pad ρ z.ofLp (ρ j) at co
    rw [pad_in] at co; exact co
  have ho : Q₀ '' covarianceClass A k δ M ⊆ (2:ℝ) • schurPrior W := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,eq⟩ := out (mem_image_of_mem _ hx)
    refine ⟨WithLp.toLp 2 (fun j => z (ρ j)),restrict_body B ρ hz,?_⟩
    ext j; exact congrFun eq (ρ j)
  obtain ⟨hQ,ci,co⟩ := covariance_cube_unit Q₀ st hi ho P hp low up
  have pos i : 0≤g (ρ i) := by dsimp [g]; linarith [(deep (ι (ρ i))).mp (mem_range_self (ρ i))]
  have nQ := windowFeatures_bound (frameSplit hf.1 idx) ι ρ g hd hm (show 0≤δ*(1+η⁻¹) by positivity) pos window
  have bound : ‖Q‖ ≤ (1+η⁻¹)/(518*M) := hQ.trans <| (div_le_div_of_nonneg_right nQ (by norm_num : (0:ℝ)≤518)).trans_eq (by field_simp)
  refine ⟨ci,co,bound,?_⟩
  calc _ ≤ (η*M)*((1+η⁻¹)/(518*M)) := mul_le_mul_of_nonneg_left bound (mul_pos hη hm).le
       _ = _ := by field_simp; ring
end Paper.CubeRecovery
