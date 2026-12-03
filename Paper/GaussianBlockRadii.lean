import Paper.GaussianClipping
import Paper.GaussianRadius

/-! The block radii in Theorem 8.1 as actual root mean squared lengths. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Threshold Lorentz Set Real
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {s r k : ℕ} {D : Mat s r}

theorem root_mean_block (c : ChainCodes D k) (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) (t : Fin k) :
    rowLengths c (stdev v) t = √(∫ ω, (rowLengths c (fun i => X i ω) t)^2 ∂P) := by
  have hh (i : Fin s) : Integrable (fun ω => if (c.row i).val=t.val then (X i ω)^2 else 0) P := by
    by_cases h : (c.row i).val=t.val
    · simpa only [h,if_true] using (marginal_second (hX i)).1
    · simp [h]
  simp only [rowLengths,radii_sq]
  rw [integral_finsetSum _ (fun i _ => hh i)]
  unfold radii
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (c.row i).val=t.val
  · simp [h,stdev,(marginal_second (hX i)).2]
  · simp [h]

theorem triangular_logarithmic [IsProbabilityMeasure P] (c : ChainCodes D k) (hk : 0<k)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) :
    let γ := gauge (schurBody D)
    let g := fun ω => γ (fun i => X i ω)
    MemLp g 2 P ∧ lpNorm g 2 P ≤ (1+2*√(log (K₀*envelopeFactor k))) *
       gauge (schurBody (TriangularLower.mask k)) (fun t => √(∫ ω, (rowLengths c (fun i => X i ω) t)^2 ∂P)) := by
  obtain ⟨i₀,hi⟩ := c.cols ⟨0,hk⟩
  have ones (j) : D j i₀=1 := by simp [c.pattern,hi]
  have eq := logarithmic_bound c hk D i₀ ones (a:=1) (le_refl _) (by simp) (by simp) X v hX
  simpa only [one_pow,one_mul,radial_gauge c (stdev v),←root_mean_block c X v hX] using eq

end Paper.GaussianClip
