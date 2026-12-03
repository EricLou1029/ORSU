import Paper.NestedCompression
import Paper.ThresholdNorm
/-! Gauge comparison between the specified Cauchy body and the compressed triangular body. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts Set Metric
open scoped Pointwise
variable {s r k : ℕ}

theorem schur_absorbent (D : Mat s r) (i₀ : Fin r) (h : ∀ j, D j i₀=1) :
    Absorbent ℝ (schurBody D) := by
  let f := (WithLp.linearEquiv 2 ℝ (Vec s)).symm
  have cf := f.toLinearMap.continuous_of_finiteDimensional
  have hN : f ⁻¹' Metric.ball (0:Space s) 1 ∈ nhds (0:Vec s) := by
    apply (cf.tendsto 0).eventually_mem; simpa using (Metric.ball_mem_nhds (0:Space s) zero_lt_one)
  apply (absorbent_nhds_zero hN).mono; intro x hx
  exact ball_subset_schur D i₀ h (f x) (by simpa only [mem_preimage,mem_ball,dist_zero_right] using (show ‖f x‖<1 by simpa using hx).le)

private theorem gauge_four {B D : Mat s r} (i₀ : Fin r) (h : ∀ j, B j i₀=1)
    (inc : schurBody B ⊆ (4:ℝ) • schurBody D) (x : Vec s) :
    gauge (schurBody D) x ≤ 4*gauge (schurBody B) x := by
  have hh := gauge_mono (schur_absorbent B i₀ h) inc x
  rw [gauge_smul_left_of_nonneg (by norm_num : (0:ℝ)≤4)] at hh
  change (4:ℝ)⁻¹*gauge (schurBody D) x≤_ at hh
  linarith

theorem cauchy_radial_gauge (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i)
    (i₀ : Fin r) (hz : a i₀=0) (c : ChainCodes (threshold g a) k) (x : Vec s) :
    gauge (schurBody (TriangularLower.mask k)) (rowLengths c x) ≤ 4*gauge (schurBody (cauchy g a)) x ∧
      gauge (schurBody (cauchy g a)) x ≤ 4*gauge (schurBody (TriangularLower.mask k)) (rowLengths c x) := by
  rw [←radial_gauge c x]
  obtain ⟨t,b⟩ := threshold_body_comparison g a hg ha i₀ hz
  exact ⟨gauge_four i₀ (fun j => by simp [cauchy,hz,(hg j).ne']) b x,
    gauge_four i₀ (fun j => by simp [threshold,hz]) t x⟩
end Paper.Threshold

