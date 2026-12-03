import Paper.TwoLevelAngles

/-! The exact oscillation of the vertical coordinate in a planar noiseless fiber. -/
noncomputable section
namespace Paper.FixedPlane

def sector (c d x z : ℝ) : Prop := x^2+z^2≤1 ∧ c*|z|≤d*|x|

theorem right_sector {c d x z : ℝ} (hd : 0≤d) (hc : d<c) (circle : c^2+d^2=1)
    (mem : sector c d x z) (data : 0≤x+z) :
    0≤d*x-c*z ∧ d*x-c*z≤2*c*d := by
  obtain ⟨disk,cone⟩ := mem
  have cp := hd.trans_lt hc
  have xp : 0≤x := by
    by_contra! neg; rw [abs_of_neg neg] at cone
    have zpos : 0≤z := by linarith
    rw [abs_of_nonneg zpos] at cone
    nlinarith only [cone,mul_nonneg cp.le data,mul_neg_of_pos_of_neg (sub_pos.mpr hc) neg]
  rw [abs_of_nonneg xp] at cone
  have zcap : |z|≤d := by
    apply le_of_sq_le_sq _ hd
    rw [sq_abs]
    have sq := pow_le_pow_left₀ (mul_nonneg cp.le (abs_nonneg z)) cone 2
    rw [mul_pow,mul_pow,sq_abs] at sq
    have c2 : c^2=1-d^2 := by linarith
    rw [c2] at sq
    nlinarith only [sq,mul_le_mul_of_nonneg_left disk (sq_nonneg d)]
  have tangent : c*x+d*|z|≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    have discr := sq_nonneg (d*x-c*|z|)
    have id : (c*x+d*|z|)^2+(d*x-c*|z|)^2=(c^2+d^2)*(x^2+|z|^2) := by ring
    rw [circle,one_mul,sq_abs] at id
    nlinarith only [id,disk,discr]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self z) cp.le]
  · have gain : 0≤c^2-d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (show 0≤c+d by linarith)]
    apply (le_of_mul_le_mul_left _ cp)
    have sl := mul_le_mul_of_nonneg_left zcap gain
    have first := mul_le_mul_of_nonneg_left tangent hd
    have last := mul_le_mul_of_nonneg_left (neg_le_abs z) (sq_nonneg c)
    nlinarith only [sl,first,last,congrArg (fun q => q*d) circle]

theorem fiber_difference {c d x z y t : ℝ} (hd : 0≤d) (hc : d<c) (circle : c^2+d^2=1)
    (p : sector c d x z) (q : sector c d y t) (eq : x+z=y+t) :
    z-t≤2*c*d/(c+d) := by
  have one {x z y t : ℝ} (p : sector c d x z) (q : sector c d y t)
      (eq : x+z=y+t) (pos : 0≤x+z) : z-t≤2*c*d/(c+d) := by
    have h := right_sector hd hc circle p pos
    have j := right_sector hd hc circle q (eq ▸ pos)
    rw [le_div_iff₀ (by linarith)]
    nlinarith only [h.1,j.2,congrArg (fun a => d*a) eq]
  rcases le_total 0 (x+z) with pos|neg
  · exact one p q eq pos
  · have negmem {a b : ℝ} (h : sector c d a b) : sector c d (-a) (-b) := by simpa [sector] using h
    have h := one (negmem q) (negmem p) (by linarith) (by linarith)
    linarith
end Paper.FixedPlane
