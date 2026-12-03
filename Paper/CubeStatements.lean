import Paper.WaveletProjection
import Paper.CovarianceCubeTransfer
import Paper.CubePriceLower
import Paper.CauchyPriceGrowth

/-! Proposition 11.3 and Corollary 11.4 of the manuscript. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice ExactLifts Threshold SpectralRecovery Real
open scoped ENNReal Pointwise
variable {n r s t p d : ℕ} {A : Endom n} {a : Fin n → ℝ} {v : Fin n → Space n}

/-- The unscaled Cauchy cube in Appendix H, with the norm of the same map. -/
theorem cauchy_cube_projection (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (d : ℕ)
    (large : 128*(2:ℝ)^d+6≤‖schurMultiplier (Threshold.cauchy g a)‖) :
    ∃ Q : Space s →L[ℝ] Space d, ‖Q‖≤1/256 ∧
      cube d (13/256) ⊆ Q '' schurPrior (Threshold.cauchy g a) ∧
      Q '' schurPrior (Threshold.cauchy g a) ⊆ cube d (259/256) := by
  obtain ⟨P,mid⟩ := Wavelet.triangular_cube_projection d
  exact cauchy_cube_projection_of_midpoints g a hg ha i₀ hz
    (enough_levels g a hg ha j₀ i₀ hz (128*2^d) (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using large)) P mid

/-- Proposition 11.3 with the stronger numerical cutoff of Appendix H. -/
theorem covariance_cube (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    (δ M : ℝ) (ι : Fin t ↪ Fin s) (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (d : ℕ) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let q := modelParameter δ M (Threshold.cauchy g α)
    1/64<cubeConstant ∧ (128*(2:ℝ)^d+6≤q → ∃ Q : Space n →L[ℝ] Space d,
      cube d cubeConstant ⊆ Q '' covarianceClass A k δ M ∧ Q '' covarianceClass A k δ M ⊆ cube d 1) := by
  obtain ⟨P,mid⟩ := Wavelet.triangular_cube_projection d
  exact ⟨cubeConstant_gt,actual_cube_of_midpoints hA hf k idx hh ht δ M ι deep P mid⟩

/-- The numerical constants C=134 and c=13/(259√5) work simultaneously in every model. -/
theorem covariance_cube_absolute (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    (δ M : ℝ) (ι : Fin t ↪ Fin s) (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (d : ℕ) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let q := modelParameter δ M (Threshold.cauchy g α)
    134*(2:ℝ)^d≤q → ∃ Q : Space n →L[ℝ] Space d,
      cube d cubeConstant ⊆ Q '' covarianceClass A k δ M ∧ Q '' covarianceClass A k δ M ⊆ cube d 1 := by
  intro _ _ _ large
  apply (covariance_cube hA hf k idx hh ht δ M ι deep d).2
  exact le_trans (by linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=d)]) large
/-- Corollary 11.4. The constants are uniform in every dimension and every
Cauchy symbol. The prices include the manuscript's zero-risk conventions. -/
theorem cauchy_vector_prices (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (hp : 0<p) :
    let B := Threshold.cauchy g a
    let K := schurPrior B
    let magnitude := √(min (p:ℝ) (growth ‖schurMultiplier B‖))
    ENNReal.ofReal ((13/259)/(2*√(8*π))*magnitude) ≤ targetNoiselessPrice p K ∧
      targetNoiselessPrice p K ≤ targetAllNoisePrice p K ∧
      targetAllNoisePrice p K ≤ ENNReal.ofReal (priceConstant*magnitude) ∧
      targetNoiselessPrice 1 K=1 ∧ targetAllNoisePrice 1 K=1 := by
  intro B K magnitude
  have ones (j) : B j i₀=1 := by simp [B,Threshold.cauchy,hz,(hg j).ne']
  have q1 := one_le_multiplier B i₀ ones j₀
  obtain ⟨hc,_,sy,ne,_⟩ := schurPrior_geometry B i₀ ones
  refine ⟨unrestricted_cube_price hc (ne.mono interior_subset) sy (by norm_num) (by norm_num) hp q1 ?_,
    targetNoiselessPrice_le_all K,cauchy_price_growth g a hg ha j₀ i₀ hz hp,cauchy_scalar_prices g a hg ha j₀ i₀ hz⟩
  intro d large
  obtain ⟨Q,_,lo,hi⟩ := cauchy_cube_projection g a hg ha j₀ i₀ hz d large
  exact ⟨_,cauchy_cube_unit Q lo hi⟩

end Paper.CubeRecovery
