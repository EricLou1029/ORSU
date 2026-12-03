import Paper.TwoLevelStates
import Paper.JointOuterCoordinates
import Paper.Discrepancy

/-! The common-offset example, with the exact rank-one covariance prior of §2. -/
noncomputable section
namespace Paper.CommonOffset
open Set ScalarPrice TwoLevel
open scoped RealInnerProductSpace

def cone (M d : ℝ) := {x : Space 3 | ‖x‖≤M ∧ |x 2|≤d*‖x‖}

theorem covariance_cone {δ M : ℝ} (hδ : 0≤δ) (gap : 2*δ<1) :
    covarianceClass (coordDiag ![(1:ℝ),1,0]) 0 δ M=cone M (sine δ 1) := by
  let v : Space 3 := EuclideanSpace.single 2 1
  let V := (ℝ ∙ v)ᗮ
  have hv : ‖v‖=1 := by simp [v]
  have vn : v≠0 := by intro eq; simp [eq] at hv
  have dim := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton vn] at dim
  have dn : Module.finrank ℝ (Space 3)=3 := by simp [Space]
  rw [dn] at dim
  have tail (x : Space 3) : Vᗮ.starProjection x = x 2 • v := by
    change (ℝ ∙ v)ᗮᗮ.starProjection x=_
    calc (ℝ ∙ v)ᗮᗮ.starProjection x = (ℝ ∙ v).starProjection x :=
           congrArg (fun W : Submodule ℝ (Space 3) => W.starProjection x) (Submodule.orthogonal_orthogonal _)
         _ = _ := ?_
    rw [Submodule.starProjection_unit_singleton ℝ hv]
    simp [v,EuclideanSpace.inner_single_left]
  have eq : nominal V 1 0=coordDiag ![(1:ℝ),1,0] := by
    ext x i
    rw [nominal_tail,tail,JointOuter.diagonal_coordinate]
    fin_cases i <;> simp [v]
  rw [←eq,compatible_states V (by norm_num) hδ (by linarith) 0 (by
    change 0<Module.finrank ℝ (ℝ ∙ v)ᗮ; omega)]
  ext x
  simp [cone,tail,norm_smul,hv,Real.norm_eq_abs]

/-- Free and state-coupled admissible pairs, respectively. -/
def free (M d ρ : ℝ) := {p : Space 3 × ℝ | p.1∈cone M d ∧ |p.2|≤ρ}
def coupled (M d ρ : ℝ) := {p : Space 3 × ℝ | p.1∈cone M d ∧ p.2=ρ*p.1 1/M}

/-- Uniform bounds of the actual Borel estimation problem on any admissible pairs. -/
def achievable (P : Set (Space 3 × ℝ)) := {r : ℝ | ∃ Δ : ℝ → ℝ, Measurable Δ ∧
  ∀ p∈P, |Δ (p.1 0+p.1 2+p.2)-(p.1 0+p.2)|≤r}

def offsetRisk (P : Set (Space 3 × ℝ)) := physicalRisk
  (fun p : P => p.val.1 0+p.val.1 2+p.val.2) (fun p : P => p.val.1 0+p.val.2) 0

theorem offsetRisk_eq {P : Set (Space 3 × ℝ)} (hne : P.Nonempty) :
    offsetRisk P=sInf (achievable P) := by
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨f,hf,_,bound⟩
    exact ⟨f,hf,fun p hp => by simpa using bound ⟨p,hp⟩ 0 (by simp)⟩
  · rintro ⟨f,hf,bound⟩
    obtain ⟨p,hp⟩ := hne
    refine ⟨f,hf,(abs_nonneg _).trans (bound p hp),?_⟩
    intro x e he
    have ez : e=0 := norm_le_zero_iff.mp he
    simpa [ez] using bound x.val x.property

private theorem lower_upper {M d ρ : ℝ} (hm : 0<M) (hd : 0≤d) (hd2 : 0≤1-2*d^2)
    {P : Set (Space 3 × ℝ)} (sub : P ⊆ {p | p.1∈cone M d})
    (all : coupled M d ρ ⊆ P) :
    IsLeast (achievable P) (M*d) := by
  let t := Real.sqrt (1-2*d^2)
  have ts : t^2=1-2*d^2 := Real.sq_sqrt hd2
  let x (u : ℝ) : Space 3 := WithLp.toLp 2 ![u,M*t,-u]
  have xn (u : ℝ) (hu : |u|=M*d) : ‖x u‖=M := by
    apply (sq_eq_sq₀ (norm_nonneg _) hm.le).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change u^2+(M*t)^2+(-u)^2=M^2
    have us : u^2=(M*d)^2 := by rw [←hu,sq_abs]
    linear_combination 2*us+M^2*ts
  have mem (u : ℝ) (hu : |u|=M*d) : (x u,ρ*(M*t)/M)∈P := by
    apply all
    refine ⟨⟨(xn u hu).le,?_⟩,rfl⟩
    change |-u|≤d*‖x u‖
    rw [abs_neg,hu,xn u hu,mul_comm]
  constructor
  · refine ⟨id,measurable_id,fun p hp => ?_⟩
    obtain ⟨n,z⟩ := sub hp
    change |p.1 0+p.1 2+p.2-(p.1 0+p.2)|≤M*d
    rw [show p.1 0+p.1 2+p.2-(p.1 0+p.2)=p.1 2 by ring,mul_comm]
    exact z.trans (mul_le_mul_of_nonneg_left n hd)
  · rintro r ⟨Δ,_,bound⟩
    have pos : 0≤M*d := mul_nonneg hm.le hd
    have p := bound _ (mem (M*d) (abs_of_nonneg pos))
    have q := bound _ (mem (-(M*d)) (by rw [abs_neg,abs_of_nonneg pos]))
    change |Δ (M*d+ -(M*d)+_)-(M*d+_)|≤r at p
    change |Δ (-(M*d)+ -(-(M*d))+_)-(-(M*d)+_)|≤r at q
    simp only [add_neg_cancel,zero_add] at p q
    linarith [(abs_le.mp p).1,(abs_le.mp q).2]

/-- Equality of the two minimax errors, both realized by returning the datum.
The coupled graph has full state and offset projections, and is proper for positive radius. -/
theorem common_offset {M δ ρ : ℝ} (hm : 0<M) (hδ : 0≤δ) (gap : 2*δ<1) (hρ : 0≤ρ) :
    let d := sine δ 1
    let K := covarianceClass (coordDiag ![(1:ℝ),1,0]) 0 δ M
    IsLeast (achievable (free M d ρ)) (M*d) ∧ IsLeast (achievable (coupled M d ρ)) (M*d) ∧
    coupled M d ρ ⊆ free M d ρ ∧ Prod.fst '' coupled M d ρ=K ∧
    Prod.snd '' coupled M d ρ={a | |a|≤ρ} ∧ (0<ρ → coupled M d ρ ⊂ free M d ρ) := by
  intro d K
  obtain ⟨dp,dc,ss,_⟩ := half_angle hδ gap
  change 0≤d at dp
  change d<cosine δ 1 at dc
  change (cosine δ 1)^2+d^2=1 at ss
  have d2 : 0≤1-2*d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr dc.le) (show 0≤cosine δ 1+d by linarith)]
  have sub : coupled M d ρ⊆free M d ρ := by
    rintro ⟨x,a⟩ ⟨hx,eq⟩
    change a=ρ*x 1/M at eq
    subst a
    refine ⟨hx,?_⟩
    change |ρ*x 1/M|≤ρ
    rw [abs_div,abs_mul,abs_of_nonneg hρ,abs_of_pos hm,div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left ((show |x 1|≤‖x‖ from PiLp.norm_apply_le x 1).trans hx.1) hρ
  refine ⟨lower_upper hm dp d2 (fun _ hp => hp.1) sub,
    lower_upper hm dp d2 (fun _ hp => hp.1) (Subset.rfl),sub,?_,?_,?_⟩
  · change _=covarianceClass _ 0 δ M
    rw [covariance_cone hδ gap]
    ext x; exact ⟨fun ⟨p,hp,e⟩ => e ▸ hp.1,fun hx => ⟨(x,ρ*x 1/M),⟨hx,rfl⟩,rfl⟩⟩
  · ext a
    constructor
    · rintro ⟨p,h,rfl⟩; exact (sub h).2
    · intro ha
      change |a|≤ρ at ha
      by_cases z : ρ=0
      · subst ρ
        have az := abs_nonpos_iff.mp ha
        subst a
        exact ⟨(0,0),⟨⟨by simpa using hm.le,by simp⟩,by simp⟩,rfl⟩
      let x : Space 3 := EuclideanSpace.single 1 (M*a/ρ)
      have xp : ‖x‖≤M := by
        simp only [x,PiLp.norm_single,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hm,abs_of_nonneg hρ]
        exact (div_le_iff₀ (lt_of_le_of_ne hρ (Ne.symm z))).mpr (mul_le_mul_of_nonneg_left ha hm.le)
      refine ⟨(x,a),⟨⟨xp,?_⟩,?_⟩,rfl⟩
      · change |x 2|≤d*‖x‖
        simpa [x,PiLp.single_apply] using mul_nonneg dp (norm_nonneg x)
      · change a=ρ*x 1/M
        simp [x]; field_simp
  · intro pos
    refine ⟨sub,fun rev => ?_⟩
    have free_mem : ((0:Space 3),ρ)∈free M d ρ := ⟨⟨by simpa using hm.le,by simp⟩,(abs_of_pos pos).le⟩
    have eq := (rev free_mem).2
    simp at eq
    exact pos.ne' eq

theorem common_offset_minimax {M δ ρ : ℝ} (hm : 0<M) (hδ : 0≤δ) (gap : 2*δ<1) (hρ : 0≤ρ) :
    let d := sine δ 1
    offsetRisk (free M d ρ)=M*d ∧ offsetRisk (coupled M d ρ)=M*d ∧
    ∀ p∈free M d ρ, |id (p.1 0+p.1 2+p.2)-(p.1 0+p.2)|≤M*d := by
  intro d
  obtain ⟨f,c,sub,_⟩ := common_offset hm hδ gap hρ
  have origin : ((0:Space 3),0)∈coupled M d ρ := ⟨⟨by simpa using hm.le,by simp⟩,by simp⟩
  refine ⟨(offsetRisk_eq ⟨_,sub origin⟩).trans f.csInf_eq,(offsetRisk_eq ⟨_,origin⟩).trans c.csInf_eq,?_⟩
  intro p hp
  change |p.1 0+p.1 2+p.2-(p.1 0+p.2)|≤M*d
  rw [show p.1 0+p.1 2+p.2-(p.1 0+p.2)=p.1 2 by ring,mul_comm]
  exact hp.1.2.trans (mul_le_mul_of_nonneg_left hp.1.1 (half_angle hδ gap).1)
end Paper.CommonOffset
