import Paper.GaussianBlockEnergy
import Paper.TriangleLogEnvelope

/-! The clipped-gauge estimate in §8 and its explicit logarithmic optimizer. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Threshold Lorentz Set Real
open scoped Pointwise ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {s r k m : ℕ} {D : Mat s r}

def envelopeFactor (k : ℕ) : ℝ := 1+2*Real.log (Sylvester.harmonicSum k)

theorem one_le_envelopeFactor {k : ℕ} (hk : 0<k) : 1≤envelopeFactor k := by
  have hh := harmonic_mono (show 1≤k from hk)
  rw [show Sylvester.harmonicSum 1=1 by norm_num [Sylvester.harmonicSum]] at hh
  dsimp [envelopeFactor]; linarith [Real.log_nonneg hh]

theorem one_le_K₀ : 1≤K₀ := by
  have h : 1≤√195 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  dsimp [K₀]; nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_left h (show 0≤2*Real.pi^2 by positivity)]

theorem residual_L2 (c : ChainCodes D k) (hk : 0<k) (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) {b : ℝ} (hb : 0≤b) :
    lpNorm (fun ω => gauge (schurBody D) (remainder X v b ω)) 2 P ≤
      √(K₀*envelopeFactor k)*exp (-b^2/8)*gauge (schurBody D) (stdev v) := by
  obtain ⟨mem,bound⟩ := triangular_residual c hk X v hX hb
  have pe := phi_triangle_scaled hk (rowLengths c (stdev v))
  rw [←radial_gauge c (stdev v)] at pe
  rw [lpNorm_two mem.aestronglyMeasurable]
  have kp := zero_le_one.trans one_le_K₀
  have ap := zero_le_one.trans (one_le_envelopeFactor hk)
  apply Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (gauge_nonneg _),?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg kp ap),←Real.exp_nat_mul]
  have ee : (2:ℕ)*(-b^2/8:ℝ)= -b^2/4 := by push_cast; ring
  rw [ee]
  apply bound.trans
  change _ ≤ K₀*envelopeFactor k * exp (-b^2/4) * _
  have re := mul_le_mul_of_nonneg_left pe (mul_nonneg kp (Real.exp_pos (-b^2/4)).le)
  dsimp only [envelopeFactor]; nlinarith only [re]

/-- The clipping estimate for every solid Schur gauge comparable to the
specified triangular block gauge, at every threshold b. -/
theorem clipping_comparison (c : ChainCodes D k) (hk : 0<k) (B : Mat s m)
    (i₀ : Fin m) (ones : ∀ j, B j i₀=1) {a : ℝ} (ha : 1≤a)
    (ab : ∀ x, gauge (schurBody B) x≤a*gauge (schurBody D) x)
    (ba : ∀ x, gauge (schurBody D) x≤a*gauge (schurBody B) x)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P)
    {b : ℝ} (hb : 0≤b) :
    let G := fun ω => gauge (schurBody B) (fun i => X i ω)
    MemLp G 2 P ∧ lpNorm G 2 P ≤ (b+a^2*√(K₀*envelopeFactor k)*exp (-b^2/8))*gauge (schurBody B) (stdev v) := by
  let t := stdev v
  let G := fun ω => gauge (schurBody B) (fun i => X i ω)
  let R := fun ω => gauge (schurBody D) (remainder X v b ω)
  let L : Ω → ℝ := fun _ => b*gauge (schurBody B) t
  have mR : MemLp R 2 P := (triangular_residual c hk X v hX hb).1
  have mL : MemLp L 2 P := memLp_const _
  have m : MemLp (L+a • R) 2 P := mL.add (mR.const_smul a)
  have nn := zero_le_one.trans ha
  have bd (ω) : ‖G ω‖≤(L+a • R) ω := by
    rw [Real.norm_eq_abs,abs_of_nonneg (gauge_nonneg _)]
    have eq : (fun i => X i ω)=clipped X v b ω+remainder X v b ω := by funext i; dsimp [clipped,remainder]; ring
    change gauge (schurBody B) (fun i => X i ω)≤_
    rw [eq]
    exact (gauge_add_le (schur_convex B) (schur_absorbent B i₀ ones) _ _).trans
      (add_le_add (clipped_gauge B i₀ ones X v hb ω) (ab _))
  have xm : AEMeasurable (fun ω i => X i ω) P := aemeasurable_pi_lambda _ (fun i => (hX i).aemeasurable)
  have gm : AEStronglyMeasurable G P := ((schur_continuous B i₀ ones).measurable.comp_aemeasurable xm).aestronglyMeasurable
  refine ⟨m.mono' gm (ae_of_all _ bd),(lpNorm_mono_real m bd).trans ((lpNorm_add_le mL (by norm_num)).trans ?_)⟩
  have r := residual_L2 c hk X v hX hb
  have l : lpNorm L 2 P=b*gauge (schurBody B) t := by
    dsimp only [L]; rw [lpNorm_const (by norm_num) (NeZero.ne P),Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hb (gauge_nonneg _))]; simp
  rw [l,lpNorm_const_smul]
  change b*gauge (schurBody B) t+|a| *lpNorm R 2 P ≤ _
  rw [abs_of_nonneg nn]
  have pos : 0≤√(K₀*envelopeFactor k)*exp (-b^2/8) := by positivity
  have rr := mul_le_mul_of_nonneg_left (r.trans (mul_le_mul_of_nonneg_left (ba t) pos)) nn
  change a*lpNorm R 2 P ≤ _ at rr
  dsimp only [t] at rr ⊢
  nlinarith only [rr]

theorem optimize {a K : ℝ} (ha : 1≤a) (hK : 1≤K) :
    let b := 2*√(Real.log (a^4*K))
    0≤b ∧ b+a^2*√K*exp (-b^2/8)=1+2*√(Real.log (a^4*K)) := by
  have a0 : 0<a := zero_lt_one.trans_le ha
  have K0 : 0<K := zero_lt_one.trans_le hK
  have p : 1≤a^4*K := by simpa using mul_le_mul (one_le_pow₀ ha) hK zero_le_one (pow_nonneg a0.le 4)
  let z := a^4*K
  have zp : 0<z := zero_lt_one.trans_le p
  have sq := Real.sq_sqrt (Real.log_nonneg p)
  have expid : exp (-(2*√(log z))^2/8) = (√z)⁻¹ := by
    rw [mul_pow]
    have he : -(2^2*√(log z)^2)/8= -(log z/2) := by dsimp only [z]; rw [sq]; ring
    rw [he,Real.exp_neg,Real.exp_half,Real.exp_log zp]
  have rt : √z=a^2*√K := by dsimp [z]; rw [Real.sqrt_mul (by positivity),show a^4=(a^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  refine ⟨by positivity,?_⟩
  change 2*√(log z)+a^2*√K*exp (-(2*√(log z))^2/8)=1+2*√(log z)
  rw [expid,←rt,mul_inv_cancel₀ (Real.sqrt_pos.mpr zp).ne',add_comm]

theorem logarithmic_bound (c : ChainCodes D k) (hk : 0<k) (B : Mat s m)
    (i₀ : Fin m) (ones : ∀ j, B j i₀=1) {a : ℝ} (ha : 1≤a)
    (ab : ∀ x, gauge (schurBody B) x≤a*gauge (schurBody D) x)
    (ba : ∀ x, gauge (schurBody D) x≤a*gauge (schurBody B) x)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) :
    let G := fun ω => gauge (schurBody B) (fun i => X i ω)
    MemLp G 2 P ∧ lpNorm G 2 P ≤ (1+2*√(Real.log (a^4*(K₀*envelopeFactor k))))*gauge (schurBody B) (stdev v) := by
  have hK : 1≤K₀*envelopeFactor k := by simpa using mul_le_mul one_le_K₀ (one_le_envelopeFactor hk) zero_le_one (zero_le_one.trans one_le_K₀)
  obtain ⟨hb,eq⟩ := optimize ha hK
  simpa only [eq] using clipping_comparison c hk B i₀ ones ha ab ba X v hX hb
end Paper.GaussianClip

