import Paper.ThresholdGauge
import Paper.GaussianClipBlocks
import Paper.LorentzEnvelope
/-! Solid Schur gauges and coordinatewise clipping in joint Gaussian arguments. -/
noncomputable section
namespace Paper.GaussianClip
open ScalarPrice ExactLifts Threshold Lorentz ProbabilityTheory MeasureTheory Set Real
open scoped Pointwise ENNReal NNReal
variable {s r k : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def stdev (v : Fin s → ℝ≥0) : Vec s := fun i => √(v i)
def clipped (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (b : ℝ) (ω : Ω) : Vec s :=
  fun i => clip (b*√(v i)) (X i ω)
def remainder (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (b : ℝ) (ω : Ω) : Vec s :=
  fun i => X i ω - clip (b*√(v i)) (X i ω)

theorem schur_convex (D : Mat s r) : Convex ℝ (schurBody D) := by
  rw [schurBody_eq_factors]; exact factors_convex .. 

theorem schur_continuous (D : Mat s r) (i₀ : Fin r) (h : ∀ j, D j i₀=1) :
    Continuous (gauge (schurBody D)) := by
  apply continuous_gauge (schur_convex D)
  let f := (WithLp.linearEquiv 2 ℝ (Vec s)).symm
  have cf := f.toLinearMap.continuous_of_finiteDimensional
  have hN : f ⁻¹' Metric.ball (0:Space s) 1 ∈ nhds (0:Vec s) := by
    apply (cf.tendsto 0).eventually_mem; simpa using (Metric.ball_mem_nhds (0:Space s) zero_lt_one)
  apply Filter.mem_of_superset hN
  intro x hx; exact ball_subset_schur D i₀ h (f x) (show ‖f x‖<1 by simpa using hx).le

theorem schur_solid_gauge (D : Mat s r) (i₀ : Fin r) (h : ∀ j, D j i₀=1)
    {x y : Vec s} (hxy : ∀ i, |x i|≤|y i|) : gauge (schurBody D) x≤gauge (schurBody D) y := by
  apply le_csInf (schur_absorbent D i₀ h).gauge_set_nonempty
  rintro t ⟨ht,hy⟩; apply gauge_le_of_mem ht.le
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne',schurBody_eq_factors] at hy ⊢
  apply factors_solid _ _ _ hy; intro i
  change |t⁻¹*x i|≤|t⁻¹*y i|
  rw [abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (hxy i) (abs_nonneg _)

omit [MeasurableSpace Ω] in
theorem clipped_gauge (D : Mat s r) (i₀ : Fin r) (h : ∀ j, D j i₀=1)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) {b : ℝ} (hb : 0≤b) (ω : Ω) :
    gauge (schurBody D) (clipped X v b ω)≤b*gauge (schurBody D) (stdev v) := by
  change _ ≤ b • gauge (schurBody D) (stdev v)
  rw [←gauge_smul_of_nonneg hb]
  apply schur_solid_gauge D i₀ h; intro i
  change |clip (b*√(v i)) (X i ω)|≤|b*√(v i)|
  rw [abs_of_nonneg (mul_nonneg hb (sqrt_nonneg _)),abs_le]
  exact ⟨le_max_left _ _,max_le (by nlinarith [mul_nonneg hb (sqrt_nonneg (v i:ℝ))]) (min_le_left _ _)⟩

theorem phi_le_of_scaled {n : ℕ} (u v : Fin n → ℝ) {a : ℝ} (ha : 0≤a)
    (h : ∀ i, u i≤a*v i) : phi u≤a*phi v := by
  apply phi_le; intro σ
  calc _ ≤ ∑ i : Fin n, Lorentz.weight i.val*(a*v (σ i)) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h _) (sq_nonneg _))
       _ = a*∑ i : Fin n, Lorentz.weight i.val*v (σ i) := by simp [Finset.mul_sum,mul_left_comm]
       _ ≤ _ := mul_le_mul_of_nonneg_left (le_phi _ _) ha

theorem expectation_le_L2 [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, f ω ∂P) ≤ lpNorm f 2 P := by
  rw [lpNorm_two hf.aestronglyMeasurable]
  have hs : (∫ ω, f ω ∂P)^2 ≤ ∫ ω, (f ω)^2 ∂P := by
    have h := variance_nonneg f P
    rw [variance_eq_sub hf] at h
    exact sub_nonneg.mp h
  exact Real.le_sqrt_of_sq_le hs
end Paper.GaussianClip



