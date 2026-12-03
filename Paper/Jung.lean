import Paper.FiberCertificate
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The Euclidean Jung bound used for the target fibers in Proposition 11.1. -/
noncomputable section
namespace Paper.VectorRisk
open Set Finset
open scoped RealInnerProductSpace
variable {G ι : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [Fintype ι]

private def center (x : ι → G) (w : ι → ℝ) : G := ∑ i, w i • x i
private def variance (x : ι → G) (w : ι → ℝ) : ℝ := (∑ i, w i * ‖x i‖^2)-‖center x w‖^2

private theorem variance_shift (x : ι → G) {w : ι → ℝ} (hw : ∑ i, w i=1) (c : G) :
    ∑ i, w i * ‖x i-c‖^2 = variance x w + ‖center x w-c‖^2 := by
  have h : ∑ i, w i * ⟪x i,c⟫ = ⟪center x w,c⟫ := by simp [center,sum_inner,real_inner_smul_left]
  simp_rw [norm_sub_sq_real,mul_add,mul_sub,show ∀ i, w i*(2*⟪x i,c⟫) = 2*(w i*⟪x i,c⟫) by intro i; ring]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,h,hw]
  dsimp only [variance]
  ring

private theorem variance_mix (x : ι → G) (w u : ι → ℝ) (t : ℝ) :
    variance x ((1-t) • w+t • u) =
      (1-t)*variance x w + t*variance x u + t*(1-t)*‖center x w-center x u‖^2 := by
  have h (i) : ((1-t) • w+t • u) i = (1-t)*w i+t*u i := rfl
  have hcen : center x ((1-t) • w+t • u) = (1-t) • center x w + t • center x u := by
    simp only [center,h,add_smul,mul_smul,sum_add_distrib,Finset.smul_sum]
  simp only [variance,hcen,h,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,
    norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  ring

private theorem finite_jung [Nonempty ι] (x : ι → G) {D : ℝ} (_hD : 0 ≤ D)
    (hd : ∀ i j, ‖x i-x j‖≤D) :
    ∃ c : G, ∀ i, 2*(Fintype.card ι:ℝ)*‖x i-c‖^2 ≤ ((Fintype.card ι:ℝ)-1)*D^2 := by
  classical
  have cont : Continuous (variance x) := by unfold variance center; fun_prop
  let i₀ := Classical.arbitrary ι
  obtain ⟨w,hw,hm⟩ := (isCompact_stdSimplex ℝ ι).exists_isMaxOn
    ⟨_,single_mem_stdSimplex ℝ i₀⟩ cont.continuousOn
  let c := center x w
  let V := variance x w
  have hV : ∑ i, w i*‖x i-c‖^2 = V := by simpa [c,V] using variance_shift x hw.2 c
  have hvpos : 0 ≤ V := hV ▸ sum_nonneg (fun i _ => mul_nonneg (hw.1 i) (sq_nonneg _))
  have cover (i : ι) : ‖x i-c‖^2 ≤ V := by
    let a := ‖x i-c‖^2
    by_contra! fail
    have apos : 0 < a := hvpos.trans_lt fail
    let t := (a-V)/(2*a)
    have tp : 0 < t := div_pos (sub_pos.mpr fail) (by positivity)
    have t1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    let u : ι → ℝ := Pi.single i (1:ℝ)
    have singleC : center x u = x i := by simp [center,u,Pi.single_apply,ite_smul]
    have singleV : variance x u = 0 := by simp [variance,singleC,u,Pi.single_apply,ite_mul]
    have feasible := (convex_stdSimplex ℝ ι) hw (single_mem_stdSimplex ℝ i)
      (sub_nonneg.mpr t1) tp.le (by ring)
    have greater := hm feasible
    change variance x ((1-t) • w+t • u) ≤ V at greater
    rw [variance_mix,singleV,singleC,norm_sub_rev] at greater
    change (1-t)*V+t*0+t*(1-t)*a ≤ V at greater
    have eq : t*(2*a)=a-V := div_mul_cancel₀ _ (by positivity)
    have hneg : 0 < t * ((1-t)*a-V) := mul_pos tp (by linarith)
    nlinarith
  have row (i : ι) : V+‖x i-c‖^2 ≤ (1-w i)*D^2 := by
    rw [norm_sub_rev]
    change variance x w + ‖center x w-x i‖^2 ≤ _
    rw [← variance_shift x hw.2]
    calc ∑ j, w j*‖x j-x i‖^2 ≤ ∑ j, (if j=i then 0 else w j*D^2) := by
           apply sum_le_sum
           intro j _
           split_ifs with h
           · simp [h]
           · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd j i) 2) (hw.1 j)
         _ = _ := by
           simp_rw [show ∀ j, (if j=i then 0 else w j*D^2) = w j*D^2 - (if j=i then w i*D^2 else 0)
             by intro j; split_ifs <;> simp_all]
           rw [sum_sub_distrib,← sum_mul,hw.2]; simp; ring
  have avg := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (row i) (hw.1 i))
  simp_rw [mul_add,show ∀ i, w i*((1-w i)*D^2) = w i*D^2 - (w i)^2*D^2 by intro i; ring] at avg
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,hw.2,hV] at avg
  have count := sq_sum_le_card_mul_sum_sq (s := univ) (f := w)
  rw [hw.2,Finset.card_univ] at count
  have cn : 0 ≤ (Fintype.card ι:ℝ) := by positivity
  refine ⟨c,fun i => ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right count (sq_nonneg D),
    mul_le_mul_of_nonneg_left avg cn,mul_le_mul_of_nonneg_left (cover i) cn]

/-- Jung's inequality with the exact dimension factor for every compact nonempty
Euclidean fiber, including a singleton or a zero-dimensional target. -/
theorem jung_fiber_radius [FiniteDimensional ℝ G] {S : Set G} (hc : IsCompact S)
    (hn : S.Nonempty) {D : ℝ} (hD : 0 ≤ D) (diam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖≤D) :
    fiberRadius S ≤ Real.sqrt ((Module.finrank ℝ G:ℝ)/(2*(Module.finrank ℝ G+1:ℝ)))*D := by
  obtain ⟨x,hx,he⟩ := radius_finite_certificate hc hn
  obtain ⟨c,hc'⟩ := finite_jung x hD (fun i j =>
    diam _ (hx (Set.mem_range_self i)) _ (hx (Set.mem_range_self j)))
  let p : ℝ := Module.finrank ℝ G
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hcoeff : 0 ≤ p/(2*(p+1)) := by positivity
  rw [← he]
  apply csInf_le (s := {r : ℝ | 0 ≤ r ∧ ∃ a : G, ∀ z ∈ Set.range x, ‖a-z‖ ≤ r})
    (show BddBelow _ from ⟨0,fun _ hr => hr.1⟩)
  refine ⟨by positivity,c,?_⟩
  rintro _ ⟨i,rfl⟩
  have h := hc' i
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  change 2*(p+1)*‖x i-c‖^2 ≤ (p+1-1)*D^2 at h
  rw [norm_sub_rev]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hD)
  change ‖x i-c‖^2 ≤ (Real.sqrt (p/(2*(p+1)))*D)^2
  rw [mul_pow,Real.sq_sqrt hcoeff,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

end Paper.VectorRisk
