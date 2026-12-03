import Paper.JointMomentNumbers
import Paper.OuterNesting

/-! Residual estimates used for the concrete joint-body moment decoder. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Threshold Lorentz Set Real
open scoped Pointwise ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {s r : ℕ}

/-- Coordinatewise clipping in the Euclidean ball part of the joint gauge. -/
theorem euclidean_remainder (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) {b : ℝ} (hb : 0≤b) :
    let f := fun ω => ‖WithLp.toLp 2 (remainder X v b ω)‖^2
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ exp (-b^2/2)*∑ i, (v i:ℝ) := by
  let f := fun i ω => excess (b*√(v i)) (X i ω)^2
  have fi (i) : Integrable (f i) P := (gaussian_residual_sq_memLp (hX i) hb).integrable (by norm_num)
  have eq (ω) : ‖WithLp.toLp 2 (remainder X v b ω)‖^2=∑ i, f i ω := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (X i ω-clip (b*√(v i)) (X i ω))^2=_
    rw [←sq_abs, abs_sub_clip (mul_nonneg hb (sqrt_nonneg _))]
  dsimp only
  simp_rw [eq]
  refine ⟨integrable_finsetSum _ (fun i _ => fi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => fi i),Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => (gaussian_excess_moments (hX i) hb).1)

/-- The Appendix F squared tail-gauge residual bound, with both factors four
from transport to the threshold pattern. The marginals may be degenerate. -/
theorem cauchy_remainder (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) {b : ℝ} (hb : 0≤b)
    (hs : stdev v∈schurBody (cauchy g a)) :
    let B := cauchy g a
    let f := fun ω => (gauge (schurBody B) (remainder X v b ω))^2
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ 4^4*K₀*spectralFactor ‖schurMultiplier B‖*exp (-b^2/4) := by
  let D := threshold g a
  let k := rowCount D
  let B := cauchy g a
  let q := ‖schurMultiplier B‖
  obtain ⟨_,_,_,_,_,_,c,_,_,_,lower,_,_⟩ := threshold_structure g a hg ha j₀ i₀ hz
  have hk : 0<k := (Nat.zero_le _).trans_lt (c.row j₀).isLt
  have comp (x : Vec s) := cauchy_radial_gauge g a hg ha i₀ hz c x
  simp only [←radial_gauge c] at comp
  have ones (j) : B j i₀=1 := by simp [B,Threshold.cauchy,hz,(hg j).ne']
  let R := fun ω => gauge (schurBody D) (remainder X v b ω)
  let G := fun ω => gauge (schurBody B) (remainder X v b ω)
  obtain ⟨mR,bound⟩ := triangular_residual c hk X v hX hb
  have ir : Integrable (fun ω => R ω^2) P := mR.integrable_sq
  have scale := ir.const_mul 16
  have pt (ω) : G ω^2≤16*(R ω)^2 := by
    have h := (comp (remainder X v b ω)).2
    have e := (sq_le_sq₀ (gauge_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤4) (gauge_nonneg _))).mpr h
    dsimp [G,R] at *; nlinarith only [e]
  have rm : AEMeasurable (remainder X v b) P := by
    apply aemeasurable_pi_lambda; intro i
    have := (hX i).aemeasurable
    dsimp [remainder,clip]; fun_prop
  have gm : AEStronglyMeasurable G P := ((schur_continuous B i₀ ones).measurable.comp_aemeasurable rm).aestronglyMeasurable
  have ig : Integrable (fun ω => G ω^2) P := scale.mono' (gm.pow 2)
    (ae_of_all _ (fun ω => by simpa [Real.norm_eq_abs] using pt ω))
  refine ⟨ig,(integral_mono ig scale pt).trans ?_⟩
  rw [integral_const_mul]
  have hH : Sylvester.harmonicSum k≤Real.pi*(q+3) := by
    apply (div_le_iff₀' Real.pi_pos).mp
    have h := (le_max_right ..).trans lower
    change Sylvester.harmonicSum k/Real.pi≤q+3; linarith
  have leA : envelopeFactor k≤spectralFactor q := by
    dsimp [envelopeFactor,spectralFactor]; linarith [Real.log_le_log (harmonic_pos hk) hH]
  have t := phi_triangle_scaled hk (rowLengths c (stdev v))
  rw [←radial_gauge c] at t
  have hB : gauge (schurBody B) (stdev v) ≤ 1 := gauge_le_one_of_mem hs
  have hD : gauge (schurBody D) (stdev v)≤4 := by linarith [(comp (stdev v)).1]
  have sq := (sq_le_sq₀ (gauge_nonneg _) (by norm_num : (0:ℝ)≤4)).mpr hD
  have E0 := zero_le_one.trans (one_le_envelopeFactor hk)
  have phi : phi (fun t => (rowLengths c (stdev v) t)^2) ≤ spectralFactor q*16 := t.trans
    (mul_le_mul leA (by norm_num at sq; exact sq) (sq_nonneg _) (E0.trans leA))
  have H := mul_le_mul_of_nonneg_left phi (mul_nonneg (zero_le_one.trans one_le_K₀) (Real.exp_pos (-b^2/4)).le)
  change 16*(∫ ω, R ω^2 ∂P) ≤ 4^4*K₀*spectralFactor q*exp (-b^2/4)
  change (∫ ω, R ω^2 ∂P)≤_ at bound
  nlinarith only [H,bound]
end Paper.GaussianClip
