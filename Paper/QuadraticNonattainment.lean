import Paper.TwoQuadratic
import Paper.Model

/-! Appendix A's zero-radius example, with actual two-dimensional operators. -/
noncomputable section
namespace Paper.QuadraticExample
open Set ScalarPrice Quadratic
open scoped RealInnerProductSpace

def first := EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)
def second := EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)
def Q := first.adjoint.comp first
def B := second.adjoint.comp second
def T := first+second

private theorem criterion {a b : ℝ} :
    (∀ x y : ℝ, (x+y)^2≤a*x^2+b*y^2) ↔ 1<a ∧ 1+(a-1)⁻¹≤b := by
  constructor
  · intro h
    have A := h 1 0; have B := h 0 1
    have al : 1<a := by
      by_contra! hn
      have e : a=1 := by linarith
      have u := h b 1; rw [e] at u; nlinarith
    have p := sub_pos.mpr al
    have v := h 1 (a-1)
    apply And.intro al
    have t : 1≤(b-1)*(a-1) := by
      by_contra! no
      have neg := mul_lt_mul_of_pos_right no p
      nlinarith only [neg,v]
    have d : (a-1)⁻¹≤b-1 := (by simpa [one_div] using (div_le_iff₀ p).mpr t)
    linarith
  · rintro ⟨ha,hb⟩ x y
    have pa := sub_pos.mpr ha
    have pb : (a-1)⁻¹≤b-1 := by linarith
    have q : 1≤(b-1)*(a-1) := (div_le_iff₀ pa).mp (by simpa [one_div] using pb)
    apply le_of_not_gt; intro bad
    have neg := mul_lt_mul_of_pos_right bad pa
    nlinarith only [neg,sq_nonneg ((a-1)*x-y),mul_nonneg (sub_nonneg.mpr q) (sq_nonneg y)]

theorem feasible_iff (a b : ℝ) :
    (0≤a ∧ 0≤b ∧ (a • Q+b • B-T.adjoint.comp T).IsPositive) ↔ 1<a ∧ 1+(a-1)⁻¹≤b := by
  have calcQ (x : Space 2) :
      (a • Q+b • B-T.adjoint.comp T).reApplyInnerSelf x =
        a*(x 0)^2+b*(x 1)^2-(x 0+x 1)^2 := by
    change ⟪a • first.adjoint (first x)+b • second.adjoint (second x)-T.adjoint (T x),x⟫=_
    rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      first.adjoint_inner_left,second.adjoint_inner_left,T.adjoint_inner_left]
    simp [T,first,second,pow_two]
  constructor
  · rintro ⟨_,_,h⟩
    apply criterion.mp; intro x y
    let u : Space 2 := WithLp.toLp 2 ![x,y]
    have q := h.2 u; rw [calcQ] at q
    change 0≤a*x^2+b*y^2-(x+y)^2 at q
    exact sub_nonneg.mp q
  · intro h
    have ha : 0≤a := by linarith [h.1]
    have hb : 0≤b := by linarith [h.2,inv_pos.mpr (sub_pos.mpr h.1)]
    refine ⟨ha,hb,((first.isPositive_adjoint_comp_self.smul_of_nonneg ha).add
      (second.isPositive_adjoint_comp_self.smul_of_nonneg hb)).isSymmetric.sub T.isPositive_adjoint_comp_self.isSymmetric,?_⟩
    intro x
    rw [calcQ]
    exact sub_nonneg.mpr (criterion.mpr h _ _)

theorem dual_nonattainment :
    IsGreatest ((fun x : Space 2 => ‖T x‖^2) '' {x | ⟪x,Q x⟫≤1 ∧ ⟪x,B x⟫≤0}) 1 ∧
    operatorDualCosts Q B T 1 0=Ioi 1 ∧ sInf (operatorDualCosts Q B T 1 0)=1 ∧
    1∉operatorDualCosts Q B T 1 0 := by
  have q (x : Space 2) : ⟪x,Q x⟫ = (x 0)^2 := by change ⟪x,first.adjoint (first x)⟫=_; rw [first.adjoint_inner_right]; simp [first,pow_two]
  have b (x : Space 2) : ⟪x,B x⟫ = (x 1)^2 := by change ⟪x,second.adjoint (second x)⟫=_; rw [second.adjoint_inner_right]; simp [second,pow_two]
  have eq : operatorDualCosts Q B T 1 0=Ioi 1 := by
    ext t; constructor
    · rintro ⟨a,b,ha,hb,f,eq⟩; norm_num at eq; subst t; exact ((feasible_iff _ _).mp ⟨ha,hb,f⟩).1
    · intro h
      obtain ⟨ha,hb,f⟩ := (feasible_iff t (1+(t-1)⁻¹)).mpr ⟨h,le_rfl⟩
      exact ⟨_,_,ha,hb,f,by ring⟩
  refine ⟨⟨?_,?_⟩,eq,?_,?_⟩
  · let x : Space 2 := WithLp.toLp 2 ![1,0]
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · rw [q]; norm_num [x]
    · rw [b]; norm_num [x]
    · norm_num [T,first,second,x]
  · rintro _ ⟨x,⟨h,l⟩,rfl⟩; rw [q] at h; rw [b] at l
    have z : x 1=0 := by nlinarith [sq_nonneg (x 1)]
    simpa [T,first,second,z,Real.norm_eq_abs] using h
  · rw [eq,csInf_Ioi]
  · simp [eq]
end Paper.QuadraticExample
