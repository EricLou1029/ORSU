import Paper.CommonOffset
import Paper.FiberRisk

/-! The three experiments of §2 with a repeated largest eigenvalue. -/
noncomputable section
namespace Paper.ThreeDimensionalExample
open Set ScalarPrice TwoLevel VectorRisk

def observation : Space 3 →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 2
def target : Space 3 →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- Taking u=±Md yields the two named vectors with identical second coordinate. -/
def witness (M d u : ℝ) : Space 3 := WithLp.toLp 2 ![u,M*Real.sqrt (1-2*d^2),-u]

private theorem two_point {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    {K : Set (Space 3)} (cp : IsCompact K) (O : Space 3 →L[ℝ] ℝ) (T : Space 3 →L[ℝ] G)
    {x y : Space 3} (hx : x∈K) (hy : y∈K) (eq : O x=O y) :
    ‖T x-T y‖/2≤VectorRisk.risk K O T 0 := by
  have h := ambiguity_le_vector_risk cp O T (ε:=0) (h:=(2:ℝ)⁻¹ • (x-y))
    ⟨x,hx,y,hy,rfl⟩ (by simp [map_sub,eq])
  simpa [map_smul,map_sub,norm_smul,div_eq_inv_mul] using h

private theorem rule_upper {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    {K : Set (Space 3)} {O : Space 3 →L[ℝ] ℝ} {T : Space 3 →L[ℝ] G}
    {f : ℝ → G} (mf : Measurable f) {r : ℝ} (hr : 0≤r)
    (hf : ∀ x∈K, ‖f (O x)-T x‖≤r) : VectorRisk.risk K O T 0≤r := by
  apply csInf_le (show BddBelow {r | ∃ f : ℝ → G, Measurable f ∧ bounds K O T 0 f r}
    from ⟨0,fun _ ⟨_,_,h⟩ => h.1⟩)
  refine ⟨f,mf,hr,fun x hx e he => ?_⟩
  simpa [norm_le_zero_iff.mp he] using hf x hx

theorem three_risks {M δ : ℝ} (hm : 0<M) (hd : 0≤δ) (gap : 2*δ<1) :
    let d := sine δ 1
    let K := covarianceClass (coordDiag ![(1:ℝ),1,0]) 0 δ M
    K=CommonOffset.cone M d ∧
    VectorRisk.risk K observation (ContinuousLinearMap.id ℝ (Space 3)) 0=M ∧
    VectorRisk.risk K (0 : Space 3 →L[ℝ] ℝ) target 0=M ∧
    VectorRisk.risk K observation target 0=M*d ∧
    (∀ u : ℝ, |u|=M*d → witness M d u ∈ K ∧ ‖witness M d u‖=M ∧
      observation (witness M d u)=0 ∧ target (witness M d u)=u) ∧
    (∀ x∈K, |observation x-target x|≤M*d) := by
  intro d K
  have cone : K=CommonOffset.cone M d := CommonOffset.covariance_cone hd gap
  obtain ⟨dp,dc,ss,_⟩ := half_angle hd gap
  change 0≤d at dp
  change d<cosine δ 1 at dc
  change (cosine δ 1)^2+d^2=1 at ss
  have d2 : 0≤1-2*d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr dc.le) (show 0≤cosine δ 1+d by linarith)]
  have w (u : ℝ) (hu : |u|=M*d) : witness M d u∈K ∧ ‖witness M d u‖=M ∧
      observation (witness M d u)=0 ∧ target (witness M d u)=u := by
    have n : ‖witness M d u‖=M := by
      apply (sq_eq_sq₀ (norm_nonneg _) hm.le).mp
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
      change u^2+(M*Real.sqrt (1-2*d^2))^2+(-u)^2=M^2
      have us : u^2=(M*d)^2 := by rw [←hu,sq_abs]
      linear_combination 2*us+M^2*(Real.sq_sqrt d2)
    refine ⟨?_,n,add_neg_cancel u,rfl⟩
    rw [cone]; refine ⟨n.le,?_⟩
    change |-u|≤d*‖witness M d u‖
    rw [abs_neg,hu,n,mul_comm]
  have scalarUpper (x) (hx : x∈K) : |observation x-target x|≤M*d := by
    rw [cone] at hx
    change |x 0+x 2-x 0|≤M*d
    rw [add_sub_cancel_left,mul_comm]
    exact hx.2.trans (mul_le_mul_of_nonneg_left hx.1 dp)
  have axis (i : Fin 3) (hi : i≠2) : EuclideanSpace.single i M∈K := by
    rw [cone]
    refine ⟨by simp [Real.norm_eq_abs,abs_of_pos hm],?_⟩
    change |(EuclideanSpace.single i M : Space 3) 2|≤d*‖EuclideanSpace.single i M‖
    simpa [PiLp.single_apply,hi,Ne.symm hi] using mul_nonneg dp (norm_nonneg (EuclideanSpace.single i M))
  have pair (i : Fin 3) (hi : i≠2) : -EuclideanSpace.single i M∈K := covarianceClass_neg (axis i hi)
  have full := two_point covarianceClass_compact observation (ContinuousLinearMap.id ℝ (Space 3))
    (axis 1 (by decide)) (pair 1 (by decide)) (by simp [observation])
  have prior := two_point covarianceClass_compact (0 : Space 3 →L[ℝ] ℝ) target
    (axis 0 (by decide)) (pair 0 (by decide)) (by simp)
  have md : 0≤M*d := mul_nonneg hm.le dp
  have plus := w (M*d) (abs_of_nonneg md)
  have minus := w (-(M*d)) (by rw [abs_neg,abs_of_nonneg md])
  have obs := two_point covarianceClass_compact observation target plus.1 minus.1 (plus.2.2.1.trans minus.2.2.1.symm)
  rw [plus.2.2.2,minus.2.2.2,sub_neg_eq_add,Real.norm_eq_abs,abs_of_nonneg (add_nonneg md md)] at obs
  refine ⟨cone,le_antisymm ?_ ?_,le_antisymm ?_ ?_,le_antisymm ?_ (by linarith only [obs]),w,scalarUpper⟩
  · exact rule_upper (f:=fun _ => 0) measurable_const hm.le (fun x hx => by simpa using hx.1)
  · simpa [sub_neg_eq_add,←two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos hm] using full
  · exact rule_upper (f:=fun _ => 0) measurable_const hm.le (fun x hx => by
      simpa [target] using (PiLp.norm_apply_le x 0).trans hx.1)
  · simpa [target,sub_neg_eq_add,←two_mul,abs_of_pos hm,Real.norm_eq_abs] using prior
  · exact rule_upper (f:=id) measurable_id md scalarUpper
end Paper.ThreeDimensionalExample
