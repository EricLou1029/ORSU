import Paper.TwoLevelPrincipal
import Paper.TwoLevelError
import Paper.TwoLevelChords

/-! A half-difference attaining the full-state benchmark, also at saturation. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n m : ℕ}

private theorem truncate (V : Submodule ℝ (Space n)) (O : Space n →L[ℝ] Space m)
    {M h ε : ℝ} (hm : 0≤M)
    (x : Space n) (hx : ‖Vᗮ.starProjection x‖≤h) (ho : ‖O x‖≤ε) :
    ∃ y : Space n, ‖y‖=min M ‖x‖ ∧ ‖Vᗮ.starProjection y‖≤h ∧ ‖O y‖≤ε := by
  by_cases small : ‖x‖≤M
  · exact ⟨x,(min_eq_right small).symm,hx,ho⟩
  have big := lt_of_not_ge small
  have pos : 0<‖x‖ := hm.trans_lt big
  let t := M/‖x‖
  have tp : 0≤t := div_nonneg hm pos.le
  have tu : t≤1 := (div_le_one pos).mpr big.le
  refine ⟨t • x,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg tp,min_eq_left big.le]; exact div_mul_cancel₀ M pos.ne'
  · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg tp]
    exact (mul_le_mul_of_nonneg_right tu (norm_nonneg _)).trans (by simpa using hx)
  · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg tp]
    exact (mul_le_mul_of_nonneg_right tu (norm_nonneg _)).trans (by simpa using ho)

theorem lower_witness (V : Submodule ℝ (Space n)) (O : Space n →L[ℝ] Space m)
    (rows : ∀ y,O (O.adjoint y)=y) (less : m<n) {s M d ε : ℝ}
    (hs : 0<s) (hs1 : s≤1) (hM : 0≤M) (hd : 0≤d) (hε : 0≤ε)
    (v : V) (uv : ‖v‖=1) (sv : ‖O v‖=s) (normal : (restricted V O).adjoint (O v)=s^2 • v)
    (floor : ∀ x : V,s*‖x‖≤‖O x‖) :
    ∃ z∈slab V M d, ‖O z‖≤ε ∧ ‖z‖=min M (secondRadius M d ε s) := by
  obtain ⟨p,w,up,uw,perp,ov,ow⟩ := principal_pair V O rows less hs hs1 v uv sv normal floor
  let c := Real.sqrt (1-s^2)
  let t := (c*(M*d)+ε)/s
  let h := t • (v:Space n)-(M*d) • w
  have tp : 0≤t := by dsimp [t,c]; positivity
  have hp : 0≤M*d := mul_nonneg hM hd
  have ovw : ⟪(v:Space n),w⟫=0 := (V.mem_orthogonal _).mp perp _ v.property
  have qv : Vᗮ.starProjection v=0 := by rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr v.property,sub_self]
  have len : ‖h‖=secondRadius M d ε s := by
    apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hs.le)).mp
    change ‖h‖^2=(secondRadius M d ε s)^2
    rw [radius_sq hM hd hε hs hs1]
    change ‖t • (v:Space n)-(M*d) • w‖^2=(M*d)^2+t^2
    rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,ovw,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg tp,abs_of_nonneg hp,uw,show ‖(v:Space n)‖=1 from uv]; ring
  have qt : ‖Vᗮ.starProjection h‖=M*d := by
    dsimp only [h]; rw [map_sub,map_smul,map_smul,qv,Submodule.starProjection_eq_self_iff.mpr perp,
      smul_zero,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,uw,mul_one]
  have obs : O h=ε • p := by
    dsimp only [h]; rw [map_sub,map_smul,map_smul,ov,ow,smul_smul,smul_smul,←sub_smul]
    congr 1; change t*s-M*d*c=ε; dsimp [t]; field_simp; ring
  have on : ‖O h‖≤ε := by rw [obs,norm_smul,Real.norm_eq_abs,abs_of_nonneg hε,up,mul_one]
  obtain ⟨z,zn,zq,zo⟩ := truncate V O hM h qt.le on
  rw [len] at zn
  exact ⟨z,⟨zn.le.trans (min_le_left ..),zq⟩,zo,zn⟩
end Paper.TwoLevel
