import Paper.GaussianClipping
import Paper.GaussianCoordinates
import Paper.GaussianRadius
import Paper.ThresholdStructure

/-! Theorem 9.2 for centered Cauchy-coordinate Gaussian data. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Threshold Lorentz Set Real
open scoped Pointwise ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {s r : ℕ}

def spectralFactor (q : ℝ) : ℝ := 1+2*log (Real.pi*(q+3))
def psi (q : ℝ) : ℝ := min q (1+2*√(log (4^4*K₀*spectralFactor q)))

/-- Theorem 9.2. Gaussian marginals suffice for this estimate, and
all singular centered joint Gaussian vectors are included. -/
theorem cauchy_gaussian (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) :
    let B := cauchy g a
    let G := fun ω => gauge (schurBody B) (fun i => X i ω)
    MemLp G 2 P ∧ lpNorm G 2 P ≤ psi ‖schurMultiplier B‖*gauge (schurBody B) (stdev v) := by
  let B := cauchy g a
  let D := threshold g a
  let k := rowCount D
  let q := ‖schurMultiplier B‖
  obtain ⟨_,_,_,_,_,_,c,_,_,_,lower,_,_⟩ := threshold_structure g a hg ha j₀ i₀ hz
  have hk : 0<k := (Nat.zero_le _).trans_lt (c.row j₀).isLt
  have comp (x : Vec s) := cauchy_radial_gauge g a hg ha i₀ hz c x
  simp only [←radial_gauge c] at comp
  have ones (j) : B j i₀=1 := by simp [B,Threshold.cauchy,hz,(hg j).ne']
  obtain ⟨mem,bound⟩ := logarithmic_bound c hk B i₀ ones (a:=4) (by norm_num) (fun x => (comp x).2)
    (fun x => (comp x).1) X v hX
  have p : 1≤q := (le_max_left ..).trans lower
  have hH : Sylvester.harmonicSum k≤Real.pi*(q+3) := by
    have h := (le_max_right ..).trans lower
    apply (div_le_iff₀' Real.pi_pos).mp
    change Sylvester.harmonicSum k/Real.pi≤q+3; linarith
  have leA : envelopeFactor k≤spectralFactor q := by
    dsimp [envelopeFactor,spectralFactor]; linarith [Real.log_le_log (harmonic_pos hk) hH]
  have leLog : log ((4:ℝ)^4*(K₀*envelopeFactor k)) ≤ log (4^4*K₀*spectralFactor q) := by
    have kk : 0<K₀ := zero_lt_one.trans_le one_le_K₀
    have aa : 0<envelopeFactor k := zero_lt_one.trans_le (one_le_envelopeFactor hk)
    apply Real.log_le_log (by positivity)
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left leA (by positivity)
  refine ⟨mem,?_⟩
  change _≤(min q (1+2*√(log (4^4*K₀*spectralFactor q))))*_
  rw [min_mul_of_nonneg _ _ (gauge_nonneg _)]
  apply le_min (euclidean_gaussian_bound B i₀ ones j₀ X v hX)
  exact bound.trans (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_le_sqrt leLog]) (gauge_nonneg _))

/-- A universal version of the source's √(1+log log(e+q)) growth rate. -/
theorem psi_growth : ∃ C₀ : ℝ, 0<C₀ ∧ ∀ q : ℝ, 1≤q →
    psi q ≤ C₀*√(1+log (log (exp 1+q))) := by
  let L := 1+|log (17*4^4*K₀)|
  let C := 1+2*√L
  have l1 : 1≤L := by dsimp [L]; linarith [abs_nonneg (log (17*4^4*K₀))]
  have lp := zero_lt_one.trans_le l1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro q hq
  have ep : 1≤log (exp 1+q) := by simpa only [Real.log_exp] using Real.log_le_log (exp_pos 1) (le_add_of_nonneg_right (a:=exp 1) (zero_le_one.trans hq))
  have hp := zero_lt_one.trans_le ep
  let z := log (log (exp 1+q))
  have zn : 0≤z := Real.log_nonneg ep
  have spec : spectralFactor q≤17*log (exp 1+q) := by
    have sum : Real.pi*(q+3)≤8*(exp 1+q) := by
      have e := Real.add_one_le_exp (1:ℝ)
      nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (show 0≤q+3 by linarith)]
    have h := Real.log_le_log (mul_pos pi_pos (by linarith)) sum
    rw [log_mul (by norm_num) (by positivity : exp 1+q≠0)] at h
    have log8 := Real.log_le_sub_one_of_pos (by norm_num : 0<(8:ℝ))
    dsimp [spectralFactor]; linarith
  have Apos : 0<spectralFactor q := by
    have h : 1≤Real.pi*(q+3) := by nlinarith [Real.pi_gt_three,mul_nonneg Real.pi_pos.le (show 0≤q-1 by linarith)]
    dsimp [spectralFactor]; linarith [Real.log_nonneg h]
  have kp := zero_lt_one.trans_le one_le_K₀
  have logBound : log (4^4*K₀*spectralFactor q)≤L+z := by
    have h := mul_le_mul_of_nonneg_left spec (show 0≤4^4*K₀ by positivity)
    have eq : 4^4*K₀*(17*log (exp 1+q))=(17*4^4*K₀)*log (exp 1+q) := by ring
    rw [eq] at h
    have hh := Real.log_le_log (by positivity : 0<4^4*K₀*spectralFactor q) h
    rw [Real.log_mul (by positivity) hp.ne'] at hh
    dsimp [L,z] at *; linarith [le_abs_self (log (17*4^4*K₀))]
  have gr : √(log (4^4*K₀*spectralFactor q)) ≤ √L*√(1+z) := by
    rw [←Real.sqrt_mul lp.le]
    exact Real.sqrt_le_sqrt (logBound.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr l1) zn]))
  have rz : 1≤√(1+z) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  apply (min_le_right ..).trans
  change 1+2*√(log (4^4*K₀*spectralFactor q)) ≤ (1+2*√L)*√(1+z)
  nlinarith only [gr,rz]
/-- The estimate on a centered Gaussian measure, with its actual coordinate
second moments and the probability integral of the squared gauge. -/
theorem cauchy_gaussian_measure (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (μ : Measure (Space s)) [IsGaussian μ]
    (centered : ∫ x, x ∂μ = 0) :
    let B := Threshold.cauchy g a
    √(∫ x : Space s, (gauge (schurBody B) x.ofLp)^2 ∂μ) ≤
      psi ‖schurMultiplier B‖ * gauge (schurBody B) (fun i => √(∫ x : Space s, (x i)^2 ∂μ)) := by
  obtain ⟨m,h⟩ := cauchy_gaussian g a hg ha j₀ i₀ hz (fun i (x : Space s) => x i) (variances μ)
    (centered_coordinate_law μ centered)
  rw [lpNorm_two m.aestronglyMeasurable] at h
  exact h
end Paper.GaussianClip
