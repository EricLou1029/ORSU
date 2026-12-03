import Paper.RankOneDirections
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Appendix C. The stated half-angle and the sharp numerical branch conditions. -/
noncomputable section
namespace Paper.TwoLevel
open Real

def sine (δ g : ℝ) := Real.sin (Real.arcsin (2*δ/g)/2)
def cosine (δ g : ℝ) := Real.cos (Real.arcsin (2*δ/g)/2)

theorem half_angle {δ g : ℝ} (hδ : 0≤δ) (hg : 2*δ<g) :
    0≤sine δ g ∧ sine δ g<cosine δ g ∧ (cosine δ g)^2+(sine δ g)^2=1 ∧
      g*cosine δ g*sine δ g=δ := by
  have gp : 0<g := by linarith
  let t := Real.arcsin (2*δ/g)/2
  have yp : 0≤2*δ/g := by positivity
  have yl : 2*δ/g<1 := (div_lt_one gp).mpr hg
  have t0 : 0≤t := by dsimp [t]; linarith [Real.arcsin_nonneg.mpr yp]
  have th : 2*t<Real.pi/2 := by dsimp [t]; linarith [Real.arcsin_lt_pi_div_two.mpr yl]
  have ep : Real.sin (2*t)=2*δ/g := by
    rw [show 2*t=Real.arcsin (2*δ/g) by dsimp [t]; ring]
    exact Real.sin_arcsin (by linarith) yl.le
  rw [Real.sin_two_mul] at ep
  have c2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],th⟩
  rw [Real.cos_two_mul'] at c2
  have c0 : 0<Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have d0 := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith [Real.pi_pos])
  change 0≤Real.sin t ∧ Real.sin t<Real.cos t ∧ _ ∧ _
  refine ⟨d0,by nlinarith [sq_nonneg (Real.cos t-Real.sin t)],?_,?_⟩
  · exact (add_comm ..).trans (Real.sin_sq_add_cos_sq _)
  · change g*Real.cos t*Real.sin t=δ
    field_simp at ep; linarith only [show 2*Real.sin t*Real.cos t*g=2*(g*Real.cos t*Real.sin t) by ring,ep]

/-- A positive leading compression of a perturbed covariance forces the acute
branch, including perturbation zero. The scalar q is a compressed reflection
eigenvalue and h is the shifted perturbed Rayleigh quotient. -/
theorem acute_of_compression {g δ q h : ℝ} (hδ : 0≤δ) (hg : 2*δ<g) (hh : 0<h)
    (bound : h^2+(g/2)^2-g*q*h≤δ^2) : 1-2*(sine δ g)^2≤q := by
  obtain ⟨d0,dc,cd,prod⟩ := half_angle hδ hg
  let d := sine δ g
  let c := cosine δ g
  change 0≤d at d0; change d<c at dc; change c^2+d^2=1 at cd; change g*c*d=δ at prod
  have gp : 0<g := by linarith
  have sq : δ^2<(g/2)^2 := by nlinarith [mul_pos (sub_pos.mpr hg) (show 0<g+2*δ by linarith)]
  have qp : 0<q := by
    by_contra! nq; have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos gp.le nq) hh.le
    nlinarith only [this,bound,sq,sq_nonneg h]
  have pos : 0<c^2-d^2 := by nlinarith [mul_pos (sub_pos.mpr dc) (show 0<c+d by linarith)]
  have discr : (g*(c^2-d^2))^2≤(g*q)^2 := by
    have identity : (g*(c^2-d^2))^2+4*δ^2=g^2 := by
      rw [←prod]; calc _ = g^2*(c^2+d^2)^2 := by ring
                       _ = _ := by rw [cd]; ring
    nlinarith only [identity,bound,sq_nonneg (2*h-g*q)]
  have le : g*(c^2-d^2)≤g*q := le_of_sq_le_sq discr (mul_nonneg gp.le qp.le)
  have final := (mul_le_mul_iff_right₀ gp).mp le
  change 1-2*d^2≤q; linarith

/-- The strict-gain threshold retains the two nonnegative square roots of the
manuscript's formula and specializes at zero noise. -/
theorem strict_gain_iff {M ε d s : ℝ} (hM : 0<M) (hε : 0≤ε)
    (hd : 0≤d) (hd1 : d≤1) (hs : 0<s) (hs1 : s≤1) :
    Real.sqrt (M^2*d^2+2*M*d*ε*Real.sqrt (1-s^2)+ε^2)/s<M ↔
      ε/M<s*Real.sqrt (1-d^2)-d*Real.sqrt (1-s^2) := by
  let c := Real.sqrt (1-s^2)
  let e := Real.sqrt (1-d^2)
  have cs : c^2=1-s^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0≤1+s by linarith)])
  have es : e^2=1-d^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (show 0≤1+d by linarith)])
  have cp : 0≤c := Real.sqrt_nonneg _
  have ep : 0≤e := Real.sqrt_nonneg _
  have equivalence : (M^2*d^2+2*M*d*ε*c+ε^2 < (M*s)^2) ↔ (ε+M*d*c)^2 < (M*s*e)^2 := by
    have id : (ε+M*d*c)^2-(M*s*e)^2 = M^2*d^2+2*M*d*ε*c+ε^2-(M*s)^2 := by
      linear_combination (M*d)^2*cs-(M*s)^2*es
    constructor <;> intro h <;> linarith
  change Real.sqrt (_+2*M*d*ε*c+_)/s<M ↔ ε/M<s*e-d*c
  rw [div_lt_iff₀ hs,Real.sqrt_lt' (by positivity),equivalence,sq_lt_sq₀ (by positivity) (by positivity),div_lt_iff₀ hM]
  constructor <;> intro h <;> linarith

theorem noiseless_threshold {d s : ℝ} (hd : 0≤d) (hd1 : d≤1) (hs : 0≤s) (hs1 : s≤1) :
    0<s*Real.sqrt (1-d^2)-d*Real.sqrt (1-s^2) ↔ d<s := by
  have ds : 0≤1-d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (show 0≤1+d by linarith)]
  have ss : 0≤1-s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0≤1+s by linarith)]
  rw [sub_pos,←sq_lt_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,Real.sq_sqrt ds,Real.sq_sqrt ss,←sq_lt_sq₀ hd hs]
  constructor <;> intro h <;> nlinarith

end Paper.TwoLevel
