import Paper.TwoLevelStates
import Paper.FixedPlaneFiber

/-! Reduction of the diagonal covariance to its two planar sectors. -/
noncomputable section
namespace Paper.FixedPlane
open Set ScalarPrice TwoLevel
open scoped RealInnerProductSpace
abbrev Plane := Space 2
def vec (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
def e₀ : Plane := (EuclideanSpace.basisFun (Fin 2) ℝ) 0
def axis : Submodule ℝ Plane := Submodule.span ℝ {e₀}
def A := TwoLevel.nominal axis 1 0
def K (δ : ℝ) := covarianceClass A 0 δ 1
def O : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0+EuclideanSpace.proj 1
def T : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
@[simp] theorem evalO (x : Plane) : O x=x 0+x 1 := rfl
@[simp] theorem evalT (x : Plane) : T x=x 1 := rfl
@[simp] theorem vec_zero (x y : ℝ) : vec x y 0=x := rfl
@[simp] theorem vec_one (x y : ℝ) : vec x y 1=y := rfl
theorem norm_coords (x : Plane) : ‖x‖^2=(x 0)^2+(x 1)^2 := by rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
theorem unit_axis : ‖e₀‖=1 := (EuclideanSpace.basisFun _ ℝ).orthonormal.norm_eq_one _
def sine (δ : ℝ) := TwoLevel.sine δ 1
def cosine (δ : ℝ) := TwoLevel.cosine δ 1

theorem projection_head (x : Plane) : axis.starProjection x=vec (x 0) 0 := by
  rw [axis,Submodule.starProjection_unit_singleton ℝ unit_axis]
  change ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) 0,x⟫ • e₀=_
  rw [EuclideanSpace.basisFun_inner]
  ext i; fin_cases i <;> simp [e₀,EuclideanSpace.basisFun_apply]

theorem diagonal_nominal (x : Plane) : A x=vec (x 0) 0 := by
  change (1:ℝ) • axis.starProjection x+(0:ℝ) • axisᗮ.starProjection x=_
  rw [one_smul,zero_smul,add_zero,projection_head]

theorem projection_tail (x : Plane) : ‖axisᗮ.starProjection x‖=|x 1| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [Submodule.starProjection_orthogonal_val,projection_head,norm_coords,sq_abs]
  simp

theorem sector_iff {δ : ℝ} (hp : 0≤δ) (hg : 2*δ<1) (x : Plane) :
    x∈K δ ↔ sector (cosine δ) (sine δ) (x 0) (x 1) := by
  have nz : e₀≠0 := fun e => by have h := unit_axis; simp [e] at h
  have rk : (0 : Fin 2).val<Module.finrank ℝ axis := by rw [axis,finrank_span_singleton nz]; decide
  have seteq := compatible_states axis (a:=1) (b:=0) (M:=1) (by norm_num) hp (by simpa using hg) (0:Fin 2) rk
  change x∈covarianceClass (nominal axis 1 0) 0 δ 1 ↔ _
  rw [seteq]; simp only [sub_zero,mem_ofPred_eq]
  change ‖x‖≤1 ∧ ‖axisᗮ.starProjection x‖≤sine δ*‖x‖ ↔ _
  rw [projection_tail]
  have ⟨d0,dc,cd,_⟩ := half_angle hp hg
  have cp := d0.trans_lt dc
  change ‖x‖≤1 ∧ |x 1|≤sine δ*‖x‖ ↔ (x 0)^2+(x 1)^2≤1 ∧ cosine δ*|x 1|≤sine δ*|x 0|
  change (cosine δ)^2+(sine δ)^2=1 at cd
  have eq : (cosine δ)^2=1-(sine δ)^2 := by linarith
  have d0' : 0≤sine δ := d0
  have cp' : 0≤cosine δ := cp.le
  rw [←sq_le_sq₀ (norm_nonneg _) zero_le_one,←sq_le_sq₀ (abs_nonneg _) (mul_nonneg d0' (norm_nonneg _)),
    ←sq_le_sq₀ (mul_nonneg cp' (abs_nonneg _)) (mul_nonneg d0' (abs_nonneg _))]
  simp only [norm_coords,mul_pow,sq_abs,one_pow,eq]
  constructor <;> rintro ⟨h,t⟩ <;> exact ⟨h,by nlinarith only [t]⟩

theorem endpoint {δ c d : ℝ} (hp : 0≤δ) (hg : 2*δ<1) (hc : c=cosine δ) (hd : d=sine δ) :
    vec c d∈K δ ∧ vec c (-d)∈K δ ∧ vec (-c) d∈K δ := by
  obtain ⟨d0,cd,circle,_⟩ := half_angle hp hg
  change 0≤sine δ at d0; change sine δ<cosine δ at cd; change (cosine δ)^2+(sine δ)^2=1 at circle
  subst c d
  simp only [sector_iff hp hg,vec_zero,vec_one,sector,neg_sq,abs_neg,
    abs_of_nonneg d0,abs_of_nonneg (d0.trans cd.le),circle,le_refl,true_and]
  constructor <;> first | constructor <;> linarith only [mul_comm (cosine δ) (sine δ)] | linarith only [mul_comm (cosine δ) (sine δ)]
end Paper.FixedPlane
