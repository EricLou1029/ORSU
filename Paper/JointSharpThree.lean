import Paper.OuterNesting
import Paper.RankOneCone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The Appendix F factor three for the specified joint semidefinite body is optimal. -/
noncomputable section
namespace Paper.JointSharp
open ScalarPrice ExactLifts JointOuter OuterNesting Matrix Real Set
open scoped RealInnerProductSpace Pointwise Topology

def basis := EuclideanSpace.basisFun (Fin 2) ℝ
def vals : Fin 2 → ℝ := ![1,0]
def A : Endom 2 := Sylvester.diagonal basis vals
def split : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
def joint (δ : ℝ) := jointBody basis.orthonormal split vals δ 1
def K (δ : ℝ) := covarianceClass A 0 δ 1
def point (δ : ℝ) : Space 2 := WithLp.toLp 2 ![√(1-4*δ^2),2*δ]

theorem positive : A.IsPositive :=
  ContinuousLinearMap.isPositive_sum _ (fun i _ => (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (by fin_cases i <;> norm_num [vals]))

theorem frame : OrderedFrame A basis vals := by
  refine ⟨basis.orthonormal,?_,fun i => Sylvester.diagonal_basis _ _ i⟩
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [vals]

theorem joint_point {δ : ℝ} (hd : 0<δ) (hg : 2*δ<1) : point δ∈joint δ := by
  have hp : 0≤1-4*δ^2 := by nlinarith [mul_nonneg (by linarith : 0≤1-2*δ) (by linarith : 0≤1+2*δ)]
  apply (opBody_iff_tailFactors (frameSplit basis.orthonormal split) _ _ hd.le zero_le_one _).mpr
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    change (√(1-4*δ^2))^2+(2*δ)^2≤1^2
    rw [sq_sqrt hp]; ring_nf; exact le_rfl
  · let W : Mat 1 1 := Matrix.of fun _ _ => 2*δ
    refine ⟨W,fun _ => 1,?_,?_,by simp,?_⟩
    · intro x
      simp [W,mulVec,dotProduct,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    · intro x
      simp [JointOuter.residual,gapMatrix,W,split,vals,mulVec,dotProduct,mul_pow]
      change (1-0:ℝ)^2*(2^2*δ^2)*x 0^2≤_
      norm_num
    · funext i; fin_cases i
      rw [DeepOuter.tail_coordinate]
      change (W *ᵥ fun _ => 1) 0=⟪basis 1,point δ⟫
      simp [W,mulVec,dotProduct,basis,point,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

private theorem opposite_sums {p q h b : ℝ} (abs_p : |p|≤b/2) (abs_q : |q|≤b/2)
    (sum : p+q=h) (mass : 1+h≤|p|+|q|) (hp : 0≤h) : 1+2*h≤b := by
  rcases le_total 0 p with a|a <;> rcases le_total 0 q with c|c
  · rw [abs_of_nonneg a,abs_of_nonneg c] at mass; linarith
  · rw [abs_of_nonneg a,abs_of_nonpos c] at mass
    linarith [(abs_le.mp abs_p).2]
  · rw [abs_of_nonpos a,abs_of_nonneg c] at mass
    linarith [(abs_le.mp abs_q).2]
  · rw [abs_of_nonpos a,abs_of_nonpos c] at mass; linarith

theorem point_forces_factor {δ b : ℝ} (hd : 0<δ) (hg : 2*δ<1) (hb : 0≤b)
    (mem : point δ∈b • halfDiff (K δ)) : 1+2*√(1-4*δ^2)≤b := by
  obtain ⟨c,d,dp,dc,unit,prod⟩ := rankOne_cap_constants hd hg
  have gap (i : Fin 2) (h : i≠0) : (1:ℝ)≤vals 0-vals i := by fin_cases i <;> simp_all [vals]
  have cap (x) (hx : x∈K δ) : c*|x 1|≤d*|x 0| := by
    simpa [basis,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using
      rankOne_cone_bound positive frame hd hg gap dp dc unit prod (j:=1) (by decide) hx
  have size (x) (hx : x∈K δ) : |x 0|≤1 := by
    have h := abs_real_inner_le_norm (basis 0) x
    rw [basis.orthonormal.norm_eq_one,one_mul] at h
    exact (by simpa [basis,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using h : |x 0|≤‖x‖).trans hx.1
  obtain ⟨w,⟨x,hx,z,hz,eq⟩,wv⟩ := mem
  change b • w = point δ at wv
  rw [eq,smul_smul] at wv
  let a := b/2
  have ap : 0≤a := by dsimp [a]; positivity
  have coord (i : Fin 2) : a*(x i-z i)=point δ i := by
    simpa [a,div_eq_mul_inv,PiLp.smul_apply,PiLp.sub_apply] using congrArg (fun t : Space 2 => t i) wv
  have h := coord 0
  change a*(x 0-z 0)=√(1-4*δ^2) at h
  have y := coord 1
  change a*(x 1-z 1)=2*δ at y
  have sq : √(1-4*δ^2)=c^2-d^2 := by
    have h' : 0≤c^2-d^2 := sub_nonneg.mpr (pow_le_pow_left₀ dp.le dc.le 2)
    have ar : 1-4*δ^2=(c^2-d^2)^2 := by
      rw [←prod]
      nlinarith [show (c^2+d^2)^2=1 by rw [unit]; norm_num]
    rw [ar,Real.sqrt_sq h']
  have mass : 1+√(1-4*δ^2)≤|a*x 0|+|-(a*z 0)| := by
    rw [sq,abs_neg,abs_mul,abs_mul,abs_of_nonneg ap]
    apply (mul_le_mul_iff_right₀ dp).mp
    have P := mul_le_mul_of_nonneg_left (cap x hx) ap
    have Q := mul_le_mul_of_nonneg_left (cap z hz) ap
    have q : a*(x 1-z 1) ≤ a*(|x 1|+|z 1|) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (x 1),neg_abs_le (z 1)]) ap
    have cp := mul_le_mul_of_nonneg_left q (dp.trans dc).le
    rw [y,←prod] at cp
    nlinarith [P,Q,cp,congrArg (fun y : ℝ => y*d) unit]
  apply opposite_sums (p:=a*x 0) (q:=-(a*z 0)) _ _ (by linarith) mass (sqrt_nonneg _)
  · rw [abs_mul,abs_of_nonneg ap]; exact mul_le_of_le_one_right ap (size x hx)
  · rw [abs_neg,abs_mul,abs_of_nonneg ap]; exact mul_le_of_le_one_right ap (size z hz)

theorem uniform_factor_three {b : ℝ} (hb : 0≤b)
    (fit : ∀ δ : ℝ, 0<δ → 2*δ<1 → joint δ ⊆ b • halfDiff (K δ)) : 3≤b := by
  have ev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), 1+2*√(1-4*δ^2)≤b := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with δ hd hg
    have half : 2*δ<1 := by change δ<1/2 at hg; linarith
    exact point_forces_factor hd half hb (fit _ hd half (joint_point hd half))
  have c : Continuous (fun δ : ℝ => 1+2*√(1-4*δ^2)) := by fun_prop
  have bound := le_of_tendsto c.continuousAt.continuousWithinAt ev
  norm_num at bound
  exact bound

end Paper.JointSharp
