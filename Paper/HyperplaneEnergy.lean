import Paper.Model

/-! Appendix E. Explicit low-energy endpoints in the two chosen hyperplanes. -/
noncomputable section
namespace Paper.HyperplaneEnergy
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def numerator (s d b c : ℝ) := b^2+c^2+2*d*b*c - (2-s)*(1-d^2)

/-- Solving the two normal equations for x−v/2 gives the pair-energy formula. -/
theorem pair_endpoints {v n m : E} (hn : ‖n‖=1) (hm : ‖m‖=1)
    (h : numerator (‖v‖^2) ⟪n,m⟫ ⟪v,n⟫ ⟪v,m⟫ < 0) :
    ∃ x y : E, ⟪x,n⟫ = 0 ∧ ⟪y,m⟫ = 0 ∧ v=x+y ∧ ‖x‖^2+‖y‖^2<1 := by
  let d := ⟪n,m⟫
  let b := ⟪v,n⟫
  let c := ⟪v,m⟫
  let D := 1-d^2
  change b^2+c^2+2*d*b*c - (2-‖v‖^2)*D < 0 at h
  have hd : |d| ≤ 1 := by simpa [d,hn,hm] using abs_real_inner_le_norm n m
  have hD : 0 < D := by
    have hle := pow_le_pow_left₀ (abs_nonneg d) hd 2
    simp only [sq_abs,one_pow] at hle
    by_contra! hz
    have hd2 : d^2=1 := by dsimp [D] at hz; linarith
    simp only [D,hd2,sub_self,mul_zero,sub_zero] at h
    have he : (d*c)^2=c^2 := by rw [mul_pow,hd2,one_mul]
    nlinarith [sq_nonneg (b+d*c)]
  let A := -(b+d*c)/(2*D)
  let B := (c+d*b)/(2*D)
  let w := A • n + B • m
  have H1 : A + B*d = -b/2 := by
    dsimp [A,B]; field_simp [hD.ne']; dsimp [D]; ring
  have H2 : A*d + B = c/2 := by
    dsimp [A,B]; field_simp [hD.ne']; dsimp [D]; ring
  have wn : ⟪w,n⟫ = -b/2 := by
    simpa [w,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,real_inner_comm m n,d] using H1
  have wm : ⟪w,m⟫ = c/2 := by
    simpa [w,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hm,d] using H2
  have wnorm : ‖w‖^2 = A*(-b/2) + B*(c/2) := by
    rw [←real_inner_self_eq_norm_sq,show ⟪w,w⟫=⟪w,A • n+B • m⟫ from rfl,
      inner_add_right,real_inner_smul_right,real_inner_smul_right,wn,wm]
  have energy : (4*D)*‖w‖^2 = b^2+c^2+2*d*b*c := by
    rw [wnorm]; dsimp [A,B]; field_simp [hD.ne']; ring
  refine ⟨(2:ℝ)⁻¹ • v+w,(2:ℝ)⁻¹ • v-w,?_,?_,by module,?_⟩
  · rw [inner_add_left,real_inner_smul_left,wn]; change (2:ℝ)⁻¹*b+-b/2=0; ring
  · rw [inner_sub_left,real_inner_smul_left,wm]; change (2:ℝ)⁻¹*c-c/2=0; ring
  · rw [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have he : ‖v‖^2/2+2*‖w‖^2 < 1 := by
      apply lt_of_mul_lt_mul_left (a:=2*D) _ (by positivity)
      nlinarith
    linarith

end Paper.HyperplaneEnergy
