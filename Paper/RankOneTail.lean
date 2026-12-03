import Paper.RankOneDirections

/-! Convexity of the parametrized tail ellipsoids in Appendix K. -/
noncomputable section
namespace Paper
open Set

private def axisSquare (d g t : ℝ) := (d^2-t^2)/(g*(g-2*t))

private theorem axis_nonneg {d g t : ℝ} (hd : 0 ≤ d) (hg : 2*d < g)
    (ht : t ∈ Icc 0 d) : 0 ≤ axisSquare d g t := by
  have h1 : 0 < g := by linarith
  have h2 : 0 < g-2*t := by linarith [ht.2]
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 ht.2 2)) (mul_pos h1 h2).le

private theorem axis_concave {d g t v a b : ℝ} (hd : 0 ≤ d) (hg : 2*d < g)
    (ht : t ∈ Icc 0 d) (hv : v ∈ Icc 0 d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a*axisSquare d g t + b*axisSquare d g v ≤ axisSquare d g (a*t+b*v) := by
  let c := a*t+b*v
  have hc : c ≤ d := by
    dsimp [c]; nlinarith [mul_le_mul_of_nonneg_left ht.2 ha,mul_le_mul_of_nonneg_left hv.2 hb]
  have g0 : 0 < g := by linarith
  have dt : 0 < g-2*t := by linarith [ht.2]
  have dv : 0 < g-2*v := by linarith [hv.2]
  have dc : 0 < g-2*c := by linarith
  have df : 0 ≤ g^2 - 4*d^2 := by nlinarith [mul_pos (sub_pos.mpr hg) (by linarith : 0<g+2*d)]
  have eqn :
      (axisSquare d g c - (a*axisSquare d g t + b*axisSquare d g v)) *
        (g*(g-2*c)*(g-2*t)*(g-2*v)) = a*b*(t-v)^2*(g^2-4*d^2) := by
    have cancel (z : ℝ) (h : 0 < g-2*z) :
        axisSquare d g z * (g*(g-2*z)) = d^2-z^2 :=
      div_mul_cancel₀ _ (mul_pos g0 h).ne'
    calc
      _ = (axisSquare d g c*(g*(g-2*c)))*(g-2*t)*(g-2*v) -
          a*(axisSquare d g t*(g*(g-2*t)))*(g-2*c)*(g-2*v) -
          b*(axisSquare d g v*(g*(g-2*v)))*(g-2*c)*(g-2*t) := by ring
      _ = _ := by
        rw [cancel c dc,cancel t dt,cancel v dv]
        dsimp [c]; rw [show b = 1-a by linarith]; ring
  have hz : 0 ≤ a*b*(t-v)^2*(g^2-4*d^2) := by positivity
  change _ ≤ axisSquare d g c
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right
    (mul_pos (mul_pos (mul_pos g0 dc) dt) dv)).mp (eqn ▸ hz))

/-- Convex combination of two scalar rotated quadratic inequalities. -/
private theorem rotated_mix {x y A B C D a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hx : x^2 ≤ A*B) (hy : y^2 ≤ C*D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*x+b*y)^2 ≤ (a*A+b*C)*(a*B+b*D) := by
  have hxy : 2*x*y ≤ A*D+B*C := by
    have hp : (x*y)^2 ≤ (A*D)*(B*C) := by
      calc (x*y)^2 = x^2*y^2 := mul_pow _ _ _
           _ ≤ (A*B)*(C*D) := mul_le_mul hx hy (sq_nonneg _) (mul_nonneg hA hB)
           _ = _ := by ring
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hA hD) (mul_nonneg hB hC))
    nlinarith [sq_nonneg (A*D-B*C)]
  nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg a),
    mul_le_mul_of_nonneg_left hy (sq_nonneg b),mul_le_mul_of_nonneg_left hxy (mul_nonneg ha hb)]

/-- Diagonal-coordinate description using nonnegative squared-axis budgets.
Zero-width axes may occur at the endpoint t=d. -/
def ellipticTail {ι : Type*} [Fintype ι] (d : ℝ) (g : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∃ t ∈ Icc 0 d, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 1 ∧
    ∀ i, (z i)^2 ≤ w i * axisSquare d (g i) t}

theorem ellipticTail_convex {ι : Type*} [Fintype ι] {d : ℝ} {g : ι → ℝ}
    (hd : 0 ≤ d) (hg : ∀ i, 2*d < g i) : Convex ℝ (ellipticTail d g) := by
  rintro x ⟨t,ht,w,hw,hsw,hx⟩ y ⟨v,hv,q,hq,hsq,hy⟩ a b ha hb hab
  let c := a*t+b*v
  have hc : c ∈ Icc 0 d := by
    refine ⟨add_nonneg (mul_nonneg ha ht.1) (mul_nonneg hb hv.1),?_⟩
    dsimp [c]; nlinarith [mul_le_mul_of_nonneg_left ht.2 ha,mul_le_mul_of_nonneg_left hv.2 hb]
  refine ⟨c,hc,fun i => a*w i+b*q i,fun i => add_nonneg (mul_nonneg ha (hw i)) (mul_nonneg hb (hq i)),?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hsw ha,mul_le_mul_of_nonneg_left hsq hb]
  · intro i
    change (a*x i+b*y i)^2 ≤ _
    exact (rotated_mix (hw i) (axis_nonneg hd (hg i) ht) (hq i) (axis_nonneg hd (hg i) hv)
      (hx i) (hy i) ha hb).trans (mul_le_mul_of_nonneg_left (axis_concave hd (hg i) ht hv ha hb hab)
        (add_nonneg (mul_nonneg ha (hw i)) (mul_nonneg hb (hq i))))

/-- The squared-axis budget description is equivalent to the union of
ellipsoids with diagonal form gᵢ(gᵢ−2t). -/
theorem ellipticTail_iff {ι : Type*} [Fintype ι] {d : ℝ} {g z : ι → ℝ}
    (hd : 0 ≤ d) (hg : ∀ i, 2*d < g i) :
    z ∈ ellipticTail d g ↔ ∃ t ∈ Icc 0 d,
      ∑ i, (z i)^2 * (g i*(g i-2*t)) ≤ d^2-t^2 := by
  classical
  constructor
  · rintro ⟨t,ht,w,hw,hs,h⟩
    have h0 : 0 ≤ d^2-t^2 := sub_nonneg.mpr (pow_le_pow_left₀ ht.1 ht.2 2)
    refine ⟨t,ht,?_⟩
    calc
      _ ≤ ∑ i, w i*(d^2-t^2) := by
        apply Finset.sum_le_sum; intro i _
        have hp : 0 < g i*(g i-2*t) := mul_pos (by linarith [hg i]) (by linarith [hg i,ht.2])
        have he := mul_le_mul_of_nonneg_right (h i) hp.le
        simpa only [axisSquare,mul_assoc,div_mul_cancel₀ _ hp.ne'] using he
      _ ≤ _ := by simpa [← Finset.sum_mul] using mul_le_mul_of_nonneg_right hs h0
  · rintro ⟨t,ht,h⟩
    let q := fun i => (z i)^2 * (g i*(g i-2*t))
    have pos (i) : 0 < g i*(g i-2*t) := mul_pos (by linarith [hg i]) (by linarith [hg i,ht.2])
    have hq (i) : 0 ≤ q i := mul_nonneg (sq_nonneg _) (pos i).le
    rcases ht.2.lt_or_eq with ht' | ht'
    · have hpos : 0 < d^2-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht') (by linarith [ht.1] : 0<d+t)]
      refine ⟨t,ht,fun i => q i/(d^2-t^2),fun i => div_nonneg (hq i) hpos.le,?_,?_⟩
      · rw [← Finset.sum_div, div_le_one hpos]
        exact h
      · intro i
        exact le_of_eq (by
          dsimp [q,axisSquare]
          field_simp [hpos.ne',(pos i).ne']
          rw [eq_div_iff (pos i).ne']; ring)
    · subst t
      have h0 : ∑ i, q i = 0 := le_antisymm (by simpa [q] using h) (Finset.sum_nonneg fun i _ => hq i)
      refine ⟨d,⟨hd,le_rfl⟩,0,by simp,by simp,?_⟩
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq i)).mp h0 i (Finset.mem_univ i)
      have hz : (z i)^2 = 0 := (mul_eq_zero.mp hi).resolve_right (pos i).ne'
      simp [hz]

end Paper
