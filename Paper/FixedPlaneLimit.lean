import Paper.FixedPlane

/-! Both fixed planar risks have first-order coefficient one. -/
noncomputable section
namespace Paper.FixedPlane
open Filter ScalarPrice
open scoped Topology
theorem planar_asymptotics :
    Tendsto (fun δ : ℝ => ScalarPrice.risk (K δ) O T 0/δ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun δ : ℝ => ScalarPrice.linearRisk (K δ) O T 0/δ) (𝓝[>] 0) (𝓝 1) := by
  have cc : Continuous cosine := by unfold cosine TwoLevel.cosine; fun_prop
  have sc : Continuous sine := by unfold sine TwoLevel.sine; fun_prop
  have c0 : cosine 0=1 := by simp [cosine,TwoLevel.cosine]
  have s0 : sine 0=0 := by simp [sine,TwoLevel.sine]
  have tc : Tendsto cosine (𝓝[>] 0) (𝓝 1) := c0 ▸ cc.continuousAt.continuousWithinAt
  have ts : Tendsto sine (𝓝[>] 0) (𝓝 0) := by
    simpa only [s0] using (show Tendsto sine (𝓝[>] 0) (𝓝 (sine 0)) from sc.continuousAt.continuousWithinAt)
  have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,0<δ ∧ 2*δ<1 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds] with δ hp hl
    exact ⟨hp,by linarith⟩
  have e1 : (fun δ => (cosine δ+sine δ)⁻¹) =ᶠ[𝓝[>] 0] (fun δ => ScalarPrice.risk (K δ) O T 0/δ) := by
    filter_upwards [ev] with δ h
    obtain ⟨r,_,_⟩ := planar_risks h.1 h.2
    obtain ⟨_,_,_,prod⟩ := TwoLevel.half_angle h.1.le h.2
    change 1*cosine δ*sine δ=δ at prod; rw [one_mul] at prod
    rw [r,prod]; field_simp [h.1.ne']
  have e2 : (fun δ => (cosine δ)⁻¹) =ᶠ[𝓝[>] 0] (fun δ => ScalarPrice.linearRisk (K δ) O T 0/δ) := by
    filter_upwards [ev] with δ h
    obtain ⟨_,r,_⟩ := planar_risks h.1 h.2
    obtain ⟨d0,dc,_,prod⟩ := TwoLevel.half_angle h.1.le h.2
    change 1*cosine δ*sine δ=δ at prod; rw [one_mul] at prod
    have cp : 0<cosine δ := d0.trans_lt dc
    rw [r]; field_simp [h.1.ne',cp.ne']; linarith
  constructor
  · apply Filter.Tendsto.congr' e1
    simpa using (tc.add ts).inv₀ (by norm_num)
  · apply Filter.Tendsto.congr' e2
    simpa using tc.inv₀ (by norm_num)
end Paper.FixedPlane
