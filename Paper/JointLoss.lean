import Paper.JointLossGeometry
import Paper.JointLossSums

/-! Loss of joint information in Section 4. -/
noncomputable section
namespace Paper.JointLoss
open Set ScalarPrice PaperGeometry
open scoped RealInnerProductSpace
variable {n : ℕ}

def profileVector (g : Fin (n+1) → ℝ) : Space (n+1) := WithLp.toLp 2 (profile g)

def target (g : Fin (n+1) → ℝ) : Space ((n+1)+2) →L[ℝ] ℝ :=
  (innerSL ℝ (gapOperator g (gapOperator g (profileVector g)))).comp (project _)

def relaxed (g : Fin (n+1) → ℝ) (M δ : ℝ) : Set (Space ((n+1)+2)) :=
  {x | ‖x‖ ≤ M ∧ ∀ j, tailSum (project _ x).ofLp j ≤ (M*δ/g j)^2}

def relative (g : Fin (n+1) → ℝ) (M δ : ℝ) : Set (Space ((n+1)+2)) :=
  {x | ‖x‖ ≤ M ∧ ∀ j, tailSum (project _ x).ofLp j ≤ (‖x‖*δ/g j)^2}

private theorem risk_of_two_states {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) {ε c : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ c)
    (hup : ∀ x ∈ K, |T x| ≤ c) {p m : E} (hp : p ∈ K) (hm : m ∈ K)
    (heq : O p = O m) (hpt : T p=c) (hmt : T m= -c) : ScalarPrice.risk K O T ε = c := by
  let D := {r | ∃ f : F → ℝ, Measurable f ∧ ScalarPrice.Bounds K O T ε f r}
  have hcD : c ∈ D := ⟨fun _ => 0,measurable_const,hc,fun x hx _ _ => by simpa using hup x hx⟩
  change sInf D = c
  refine le_antisymm (csInf_le ⟨0,fun _ ⟨_,_,h⟩ => h.1⟩ hcD) (le_csInf ⟨c,hcD⟩ ?_)
  rintro r ⟨f,_,h⟩
  have h₁ := (abs_le.mp (h.2 p hp 0 (by simpa using he))).1
  have h₂ := (abs_le.mp (h.2 m hm 0 (by simpa using he))).2
  rw [add_zero,heq,hpt] at h₁
  rw [add_zero,hmt] at h₂
  linarith

private theorem gap_sq (g : Fin (n+1) → ℝ) (z : Space (n+1)) :
    ‖gapOperator g z‖^2 = ∑ i, (g i*z i)^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,gap_apply]

private theorem profile_norm {g : Fin (n+1) → ℝ} (hp : ∀ i, 0 < g i) (hm : Monotone g) :
    ‖profileVector g‖ = (g 0)⁻¹ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (hp _).le)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa [profileVector,tailSum] using tailSum_profile g hp hm 0

private theorem gap_profile_norm (g : Fin (n+1) → ℝ) :
    ‖gapOperator g (profileVector g)‖ = Real.sqrt (energy g) := by
  have e : ‖gapOperator g (profileVector g)‖^2 = energy g := gap_sq g _
  rw [← e,Real.sqrt_sq (norm_nonneg _)]

private theorem target_formula {g : Fin (n+1) → ℝ} (hp : ∀ i, 0 < g i) (x : Space ((n+1)+2)) :
    target g x = ⟪gapOperator g (profileVector g),gapOperator g (project _ x)⟫ := by
  have h : (gapOperator g).IsPositive := ContinuousLinearMap.isPositive_sum _ fun i _ =>
    (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (hp i).le
  exact h.isSymmetric _ _

private theorem target_profile {g : Fin (n+1) → ℝ} (hp : ∀ i, 0 < g i) (a c : ℝ) :
    target g (state 0 a (c • profileVector g)) = c*energy g := by
  rw [target_formula hp,project_state,map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,gap_sq]
  rfl

theorem target_ne_zero (g : Fin (n+1) → ℝ) (hp : ∀ i, 0 < g i) (hm : Monotone g) :
    target g ≠ 0 := by
  intro hz
  have h := target_profile hp 0 1
  rw [hz,one_mul] at h
  exact (energy_pos g hp hm).ne' h.symm

private theorem scale_tail (c : ℝ) (z : Space (n+1)) (j : Fin (n+1)) :
    tailSum (c • z).ofLp j = c^2*tailSum z.ofLp j := by
  unfold tailSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (c*(z i))^2=_
  ring

/-- The covariance class obeys the tail constraints at its actual amplitude,
and the relative-amplitude class is contained in the fixed-amplitude class. -/
theorem relaxation_inclusions (g : Fin (n+1) → ℝ) (hp : ∀ i, 0 < g i) (hm : Monotone g)
    {L α M δ : ℝ} (hδ : 0 ≤ δ) (hL : L-α=δ) :
    covarianceClass (nominal L α g) 0 δ M ⊆ relative g M δ ∧ relative g M δ ⊆ relaxed g M δ := by
  constructor
  · intro x hx
    refine ⟨hx.1,fun j => ?_⟩
    let z := project _ x
    have hg := projected_bound hL (fun i => (hp i).le) hx
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mpr hg
    rw [gap_sq] at hs
    have hsum : (g j)^2 * tailSum z.ofLp j ≤ ∑ i, (g i*z i)^2 := by
      rw [tailSum,Finset.mul_sum]
      calc
        _ ≤ ∑ i ∈ Finset.Ici j, (g i*z i)^2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            ((sq_le_sq₀ (hp j).le (hp i).le).mpr (hm (Finset.mem_Ici.mp hi))) (sq_nonneg _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos (hp j))]
    simpa only [mul_comm (tailSum _ _),mul_comm ‖x‖ δ] using hsum.trans hs
  · rintro x ⟨hx,hs⟩
    refine ⟨hx,fun j => (hs j).trans ?_⟩
    exact (sq_le_sq₀ (div_nonneg (mul_nonneg (norm_nonneg _) hδ) (hp j).le)
        (div_nonneg (mul_nonneg ((norm_nonneg _).trans hx) hδ) (hp j).le)).mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx hδ) (hp j).le)

/-- The original covariance risk and the error for both relaxations in
Proposition 4.1, at every observation noise radius. -/
theorem loss_of_joint_information (g : Fin (n+1) → ℝ) {M δ L ε : ℝ}
    (hM : 0 < M) (hδ : 0 < δ) (hg0 : δ ≤ g 0) (hg : StrictMono g)
    (hL : g (Fin.last n)+δ ≤ L) (hε : 0 ≤ ε) :
    let A := nominal L (L-δ) g
    ScalarPrice.risk (covarianceClass A 0 δ M) (observation _) (target g) ε = M*δ*Real.sqrt (energy g) ∧
    ScalarPrice.risk (relaxed g M δ) (observation _) (target g) ε = M*δ*energy g ∧
    ScalarPrice.risk (relative g M δ) (observation _) (target g) ε = M*δ*energy g := by
  let A := nominal L (L-δ) g
  let K := covarianceClass A 0 δ M
  let v := profileVector g
  let t := M*δ
  let s := Real.sqrt (energy g)
  have ht : 0 < t := mul_pos hM hδ
  have hlow (j) : δ ≤ g j := hg0.trans (hg.monotone (Fin.zero_le j))
  have hp (j) : 0 < g j := hδ.trans_le (hlow j)
  have hcap (j) : g j ≤ L-δ := by linarith [hg.monotone (Fin.le_last j)]
  have hα : 0 ≤ L-δ := (hp 0).le.trans (hcap 0)
  have hα' : L-(L-δ)=δ := by ring
  have hs : 0 < s := Real.sqrt_pos.mpr (energy_pos g hp hg.monotone)
  have hs2 : s^2=energy g := Real.sq_sqrt (energy_pos g hp hg.monotone).le
  have hG : ‖gapOperator g v‖=s := gap_profile_norm g
  have hin := relaxation_inclusions g hp hg.monotone (M := M) hδ.le hα'
  have noiseK : ScalarPrice.risk K (observation _) (target g) ε = t*s := by
    let c := t/s
    have hc : 0 < c := div_pos ht hs
    have hnorm (d : ℝ) (hd : |d|=c) : ‖gapOperator g (d • v)‖ ≤ t := by
      rw [map_smul,norm_smul,Real.norm_eq_abs,hd,hG]
      exact (div_mul_cancel₀ _ hs.ne').le
    let a := Real.sqrt (M^2-‖c • v‖^2)
    have p : state 0 a (c • v) ∈ K :=
      anchored_state hδ hM hα' hα hlow hcap (hnorm c (abs_of_pos hc))
    have m : state 0 a ((-c) • v) ∈ K := by
      have eq : ‖(-c) • v‖ = ‖c • v‖ := by simp
      simpa only [eq] using anchored_state hδ hM hα' hα hlow hcap
        (hnorm (-c) (by simp [hc.le]))
    apply risk_of_two_states K _ _ hε (mul_nonneg ht.le hs.le) _ p m (by simp)
    · rw [target_profile hp,← hs2]; dsimp only [c]; field_simp
    · rw [target_profile hp,← hs2]; dsimp only [c]; field_simp
    · intro x hx
      rw [target_formula hp]
      have bound := (projected_bound hα' (fun j => (hp j).le) hx).trans
        (mul_le_mul_of_nonneg_left hx.1 hδ.le)
      calc
        _ ≤ ‖gapOperator g v‖*‖gapOperator g (project _ x)‖ := abs_real_inner_le_norm _ _
        _ ≤ s*(δ*M) := hG ▸ mul_le_mul_of_nonneg_left bound (norm_nonneg _)
        _ = _ := by dsimp [t]; ring
  have Fup (x : Space ((n+1)+2)) (hx : x ∈ relaxed g M δ) : |target g x| ≤ t*energy g := by
    let z := project _ x
    have hzn : ‖gapOperator g z‖ ≤ t*s := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht.le hs.le)).mp
      rw [mul_pow,hs2,gap_sq]
      exact weighted_tail_bound g z.ofLp hp hg.monotone t hx.2
    rw [target_formula hp]
    calc
      _ ≤ ‖gapOperator g v‖*‖gapOperator g z‖ := abs_real_inner_le_norm _ _
      _ ≤ s*(t*s) := by rw [hG]; exact mul_le_mul_of_nonneg_left hzn hs.le
      _ = _ := by rw [← hs2]; ring
  have htv : ‖t • v‖ ≤ M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,profile_norm hp hg.monotone]
    rw [← div_eq_mul_inv,div_le_iff₀ (hp 0)]
    exact mul_le_mul_of_nonneg_left hg0 hM.le
  let a := Real.sqrt (M^2-‖t • v‖^2)
  have hyp (d : ℝ) (hd : |d|=t) : state 0 a (d • v) ∈ relative g M δ := by
    have he : ‖d • v‖=‖t • v‖ := by simp only [norm_smul,Real.norm_eq_abs,hd,abs_of_pos ht]
    have hnorm : ‖state 0 a (d • v)‖=M := by
      apply (sq_eq_sq₀ (norm_nonneg _) hM.le).mp
      rw [state_norm_sq,he,Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hM.le).mpr htv))]
      ring
    refine ⟨hnorm.le,fun j => ?_⟩
    rw [project_state,hnorm,scale_tail]
    have he' := tailSum_profile g hp hg.monotone j
    change tailSum v.ofLp j = _ at he'
    rw [he',← sq_abs d,hd,div_pow]
    dsimp [t]
    apply le_of_eq
    ring
  have p := hyp t (abs_of_pos ht)
  have m := hyp (-t) (by simp [ht.le])
  have hpt : target g (state 0 a (t • v)) = t*energy g := target_profile hp _ _
  have hmt : target g (state 0 a ((-t) • v)) = -(t*energy g) := by rw [target_profile hp,neg_mul]
  refine ⟨noiseK,?_,?_⟩
  · exact risk_of_two_states _ _ _ hε (mul_nonneg ht.le (energy_pos g hp hg.monotone).le)
      Fup (hin.2 p) (hin.2 m) (by simp) hpt hmt
  · exact risk_of_two_states _ _ _ hε (mul_nonneg ht.le (energy_pos g hp hg.monotone).le)
      (fun x hx => Fup x (hin.2 hx)) p m (by simp) hpt hmt

private theorem risk_scale_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) (ε : ℝ) {M c : ℝ}
    (hM : 0 ≤ M) (hK : ∀ x ∈ K, ‖x‖ ≤ M) (hc : 0 < c) :
    ScalarPrice.risk K O (c • T) ε ≤ c * ScalarPrice.risk K O T ε := by
  let D (A : E →L[ℝ] ℝ) := {r | ∃ f : F → ℝ, Measurable f ∧ ScalarPrice.Bounds K O A ε f r}
  have hn : (D T).Nonempty := by
    refine ⟨‖T‖*M,fun _ => 0,measurable_const,mul_nonneg (norm_nonneg _) hM,?_⟩
    intro x hx _ _
    simpa only [zero_sub,abs_neg,←Real.norm_eq_abs] using
      (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hK x hx) (norm_nonneg _))
  change sInf (D (c • T)) ≤ c*sInf (D T)
  rw [mul_comm c,← div_le_iff₀ hc]
  apply le_csInf hn
  rintro r ⟨f,hf,hr,h⟩
  rw [div_le_iff₀ hc,mul_comm r c]
  apply csInf_le (s := D (c • T)) ⟨0,fun _ ⟨_,_,h'⟩ => h'.1⟩
  refine ⟨fun y => c*f y,measurable_const.mul hf,mul_nonneg hc.le hr,?_⟩
  intro x hx e he
  change |c*f (O x+e)-c*T x| ≤ c*r
  rw [←mul_sub,abs_mul,abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (h x hx e he) hc.le

/-- Positive rescaling of a scalar target rescales its risk, in particular
when the target is normalized by its Euclidean dual norm. -/
theorem risk_scale {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) (ε : ℝ) {M c : ℝ}
    (hM : 0 ≤ M) (hK : ∀ x ∈ K, ‖x‖ ≤ M) (hc : 0 < c) :
    ScalarPrice.risk K O (c • T) ε = c * ScalarPrice.risk K O T ε := by
  refine le_antisymm (risk_scale_le K O T ε hM hK hc) ?_
  have h := risk_scale_le K O (c • T) ε hM hK (inv_pos.mpr hc)
  rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul,← div_eq_inv_mul,le_div_iff₀ hc] at h
  simpa only [mul_comm c] using h

/-- Exact geometric separation factor, including invariance under arbitrary
positive target normalization, for every noise level. -/
theorem geometric_loss_ratio (n : ℕ) {M δ L ε c : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hL : (2:ℝ)^(n+1)*δ+δ ≤ L) (hε : 0 ≤ ε) (hc : 0 < c) :
    let g := fun i : Fin (n+1) => (2:ℝ)^(i.val+1)*δ
    let K := covarianceClass (nominal L (L-δ) g) 0 δ M
    ScalarPrice.risk (relaxed g M δ) (observation _) (c • target g) ε /
      ScalarPrice.risk K (observation _) (c • target g) ε = Real.sqrt (1+3*(n:ℝ)/4) := by
  let g := fun i : Fin (n+1) => (2:ℝ)^(i.val+1)*δ
  let K := covarianceClass (nominal L (L-δ) g) 0 δ M
  have hg : StrictMono g := fun i j hij =>
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) (Nat.succ_lt_succ hij)) hδ
  have hg0 : δ ≤ g 0 := by simp [g]; linarith
  obtain ⟨hK,hF,_⟩ := loss_of_joint_information g hM hδ hg0 hg hL hε
  change ScalarPrice.risk (relaxed g M δ) (observation _) (c • target g) ε /
    ScalarPrice.risk K (observation _) (c • target g) ε = _
  rw [risk_scale _ _ _ _ hM.le (fun x hx => hx.1) hc,
    risk_scale K _ _ _ hM.le (fun x hx => hx.1) hc,hK,hF]
  have S : 0 < energy g := energy_pos g (fun i => by dsimp [g]; positivity) hg.monotone
  rw [← geometric_energy δ hδ (n := n)]
  change c*(M*δ*energy g)/(c*(M*δ*Real.sqrt (energy g)))=Real.sqrt (energy g)
  field_simp [(Real.sqrt_pos.mpr S).ne']
  nlinarith only [Real.sq_sqrt S.le]

/-- The divergence is realized by actual normalized targets and admissible
nominal covariances, choosing the smallest permitted top eigenvalue in each
dimension. -/
theorem normalized_geometric_risk_diverges {M δ ε : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hε : 0 ≤ ε) :
    Filter.Tendsto (fun n : ℕ =>
      let g := fun i : Fin (n+1) => (2:ℝ)^(i.val+1)*δ
      let L := (2:ℝ)^(n+1)*δ+δ
      let T := ‖target g‖⁻¹ • target g
      ScalarPrice.risk (relaxed g M δ) (observation _) T ε /
        ScalarPrice.risk (covarianceClass (nominal L (L-δ) g) 0 δ M) (observation _) T ε)
      Filter.atTop Filter.atTop := by
  apply Filter.Tendsto.congr' _ geometric_ratio_tendsto
  apply Filter.Eventually.of_forall
  intro n
  let g := fun i : Fin (n+1) => (2:ℝ)^(i.val+1)*δ
  have hg : StrictMono g := fun i j hij =>
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) (Nat.succ_lt_succ hij)) hδ
  have ht := target_ne_zero g (fun i => by dsimp [g]; positivity) hg.monotone
  exact (geometric_loss_ratio n hM hδ le_rfl hε (inv_pos.mpr (norm_pos_iff.mpr ht))).symm

end Paper.JointLoss
