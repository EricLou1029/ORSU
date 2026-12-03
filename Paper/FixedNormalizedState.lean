import Paper.FixedCorrection

/-! Two feasible local graph states with the common normalization Hδ. -/
noncomputable section
namespace Paper.FixedExperiment
open Set ScalarPrice PaperGeometry LocalGraph
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (c : Geometry E F)

def finiteFactor (κ d₀ t : ℝ) := Real.sqrt ((1+(κ+1)*d₀)^2+t^2)

theorem finiteFactor_one {κ d₀ t : ℝ} (hk : 1≤κ) (hd : 0≤d₀) :
    1≤finiteFactor κ d₀ t := by
  apply Real.le_sqrt_of_sq_le
  have h : 1≤1+(κ+1)*d₀ := by nlinarith [mul_nonneg (show 0≤κ+1 by linarith) hd]
  nlinarith only [pow_le_pow_left₀ zero_le_one h 2,sq_nonneg t]

theorem normalized_state {κ d₀ δ : ℝ} (hk : 1≤κ) (hd : 0≤d₀) (hδ : 0<δ) (hg : 2*δ<c.gap)
    (bound : ∀ Y : E →L[ℝ] F, ‖LocalGraph.residual c.H c.L Y‖≤κ*c.gap*‖Y‖)
    {X : E →L[ℝ] F} (rx : X∈operatorBall c) {a u : E} (hm : ‖a‖=c.M)
    (shift : ‖u‖≤c.M*d₀) (σ : ℝ) (sign : |σ|=1) :
    let H := finiteFactor κ d₀ (δ/c.gap)
    let b := (1+κ*d₀) • a+σ • u
    WithLp.toLp 2 (H⁻¹ • b,δ • (H⁻¹ • (σ • X a)))∈c.K δ := by
  let H := finiteFactor κ d₀ (δ/c.gap)
  let b := (1+κ*d₀) • a+σ • u
  let z := X a
  have mp := c.amplitude_pos
  have gp := c.gap_pos
  have kp := zero_lt_one.trans_le hk
  have hp : 0<H := zero_lt_one.trans_le (finiteFactor_one hk hd)
  have us : ‖σ • u‖≤c.M*d₀ := by rw [norm_smul,Real.norm_eq_abs,sign,one_mul]; exact shift
  obtain ⟨Y,ry,hit⟩ := correct_graph c hk hd bound rx hm us
  have zp : ‖z‖≤c.M/c.gap := ((X.le_opNorm a).trans (mul_le_mul_of_nonneg_right (operator_norm c rx) (norm_nonneg a))).trans_eq (by rw [hm]; ring)
  have hb : ‖b‖≤c.M*(1+(κ+1)*d₀) := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1+κ*d₀),hm]
    linarith only [us,show (1+κ*d₀)*c.M+c.M*d₀=c.M*(1+(κ+1)*d₀) by ring]
  have hz : δ*‖z‖≤c.M*(δ/c.gap) := (mul_le_mul_of_nonneg_left zp hδ.le).trans_eq (by ring)
  have circle : H^2=(1+(κ+1)*d₀)^2+(δ/c.gap)^2 := Real.sq_sqrt (by positivity)
  have amp : ‖(WithLp.toLp 2 (H⁻¹ • b,δ • (H⁻¹ • (σ • z))) : HilbertPair E F)‖≤c.M := by
    apply le_of_sq_le_sq _ mp.le
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖H⁻¹ • b‖^2+‖δ • (H⁻¹ • (σ • z))‖^2≤_
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),abs_of_pos hδ,sign,one_mul]
    calc _ = (‖b‖^2+(δ*‖z‖)^2)/H^2 := by ring
         _ ≤ _ := by
           rw [div_le_iff₀ (sq_pos_of_pos hp),circle]
           nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2,pow_le_pow_left₀ (mul_nonneg hδ.le (norm_nonneg _)) hz 2]
  apply (c.graph δ hδ hg _ _ amp).1
  refine ⟨σ • Y,?_,?_⟩
  · rw [scale_residual c,norm_smul,Real.norm_eq_abs,sign,one_mul]; exact ry
  · change σ • Y (H⁻¹ • b)=H⁻¹ • (σ • X a)
    rw [map_smul,show Y b=X a from hit,smul_comm]
end Paper.FixedExperiment
