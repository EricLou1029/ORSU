import Paper.ClipGauge
import Paper.LorentzMoments
import Paper.TrianglePolar

/-! Exact Gaussian clipping residual estimate before the deterministic envelope is specialized. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Threshold Lorentz Set Real
open scoped Pointwise ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {s r k : ℕ} {D : Mat s r}

def K₀ : ℝ := 2*Real.pi^2*Real.sqrt 195

def blockEnergy (c : ChainCodes D k) (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (b : ℝ) (t : Fin k) (ω : Ω) := (rowLengths c (remainder X v b ω) t)^2

omit [IsProbabilityMeasure P] in
theorem block_energy_moment (c : ChainCodes D k) (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) {b : ℝ} (hb : 0≤b) (t : Fin k) :
    MemLp (blockEnergy c X v b t) 2 P ∧ lpNorm (blockEnergy c X v b t) 2 P ≤
      √3*exp (-b^2/4)*(rowLengths c (stdev v) t)^2 := by
  let F := fun (i : Fin s) => if c.row i=t then (fun ω => excess (b*√(v i)) (X i ω)^2) else 0
  have eq : blockEnergy c X v b t = ∑ i, F i := by
    funext ω; rw [Finset.sum_apply]; unfold blockEnergy rowLengths; rw [radii_sq]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : c.row i=t
    · simp only [F,h,if_true,remainder]
      rw [←sq_abs,abs_sub_clip (mul_nonneg hb (sqrt_nonneg _))]
    · simp [F,h,Fin.val_inj]
  have m (i) : MemLp (F i) 2 P := by
    by_cases h : c.row i=t
    · simpa only [F,h,if_true] using gaussian_residual_sq_memLp (hX i) hb
    · simp [F,h]
  have bo (i) : lpNorm (F i) 2 P ≤ √3*exp (-b^2/4)*(if c.row i=t then (v i:ℝ) else 0) := by
    by_cases h : c.row i=t
    · simpa only [F,h,if_true] using gaussian_squared_residual (hX i) hb
    · simp [F,h]
  rw [eq]
  refine ⟨?_,(lpNorm_sum_le (fun i _ => m i) (by norm_num)).trans ?_⟩
  · rw [show (∑ i, F i)=(fun ω => ∑ i, F i ω) by funext ω; simp]
    exact memLp_finsetSum _ (fun i _ => m i)
  · unfold rowLengths; rw [radii_sq,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    simpa only [stdev,Real.sq_sqrt (show (0:ℝ)≤v i by positivity),Fin.val_inj] using bo i

theorem gaussian_envelope (c : ChainCodes D k) (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) {b : ℝ} (hb : 0≤b) :
    let E := blockEnergy c X v b
    MemLp (fun ω => phi (fun t => E t ω)) 2 P ∧
      (∫ ω, phi (fun t => E t ω) ∂P) ≤ √195*exp (-b^2/4)*phi (fun t => (rowLengths c (stdev v) t)^2) := by
  let E := blockEnergy c X v b
  have mem (t) := (block_energy_moment c X v hX hb t).1
  have bound (t) := (block_energy_moment c X v hX hb t).2
  obtain ⟨me,le⟩ := envelope_moments E mem (fun _ _ => sq_nonneg _)
  refine ⟨me,(expectation_le_L2 me).trans (le.trans ?_)⟩
  have h := phi_le_of_scaled (fun t => lpNorm (E t) 2 P) (fun t => (rowLengths c (stdev v) t)^2)
    (show 0≤√3*exp (-b^2/4) by positivity) bound
  have hs : √65*√3=√195 := by rw [←Real.sqrt_mul (by norm_num)]; norm_num
  calc _ ≤ √65*(√3*exp (-b^2/4)*phi (fun t => (rowLengths c (stdev v) t)^2)) := mul_le_mul_of_nonneg_left h (sqrt_nonneg _)
       _ = _ := by rw [←mul_assoc,←mul_assoc,hs]

/-- Clipped triangular block residuals have the precise K₀ times exponential
second moment before substituting the deterministic logarithmic envelope. -/
theorem triangular_residual (c : ChainCodes D k) (hk : 0<k)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P)
    {b : ℝ} (hb : 0≤b) :
    let R := fun ω => gauge (schurBody D) (remainder X v b ω)
    MemLp R 2 P ∧ (∫ ω, (R ω)^2 ∂P) ≤ K₀*exp (-b^2/4)*phi (fun t => (rowLengths c (stdev v) t)^2) := by
  let E := blockEnergy c X v b
  let R := fun ω => gauge (schurBody D) (remainder X v b ω)
  have ⟨hm,he⟩ := gaussian_envelope c X v hX hb
  have point (ω) : (R ω)^2≤2*Real.pi^2*phi (fun t => E t ω) := by
    dsimp only [R]; rw [radial_gauge]; exact gauge_sq_le_phi _
  obtain ⟨i₀,h₀⟩ := c.cols ⟨0,hk⟩
  have gc := schur_continuous D i₀ (fun j => by simp [c.pattern,h₀])
  have rm : AEMeasurable (remainder X v b) P := by
    apply aemeasurable_pi_lambda; intro i
    have := (hX i).aemeasurable
    dsimp [remainder,clip]; fun_prop
  have mR : AEStronglyMeasurable R P := (gc.measurable.comp_aemeasurable rm).aestronglyMeasurable
  have ie := (hm.integrable (by norm_num : (1:ℝ≥0∞)≤2)).const_mul (2*Real.pi^2)
  have iR : Integrable (fun ω => (R ω)^2) P := ie.mono' (mR.pow 2) (ae_of_all _ (fun ω => by simpa [Real.norm_eq_abs] using point ω))
  refine ⟨(memLp_two_iff_integrable_sq mR).mpr iR,?_⟩
  calc _ ≤ ∫ ω, (2*Real.pi^2)*phi (fun t => E t ω) ∂P := integral_mono iR ie point
       _ ≤ _ := by rw [integral_const_mul]; dsimp only [K₀]; rw [mul_assoc (2*Real.pi^2)]; nlinarith only [mul_le_mul_of_nonneg_left he (show 0≤2*Real.pi^2 by positivity)]
end Paper.GaussianClip


