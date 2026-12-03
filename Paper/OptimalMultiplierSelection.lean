import Paper.RayRisk
import Paper.MeasurableInverse

/-! The positive-noise multiplier selection in Appendix I. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Set VectorRisk Filter
open scoped Topology RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] {n m p : ℕ}

theorem positive_operator_closed : IsClosed {A : Endom n | A.IsPositive} := by
  simp only [ContinuousLinearMap.isPositive_iff,LinearMap.IsSymmetric,ofPred_and,ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter; intro u; apply isClosed_iInter; intro v
    change IsClosed {A : Endom n | ⟪A u,v⟫=⟪u,A v⟫}
    apply isClosed_eq <;> fun_prop
  · apply isClosed_iInter; intro u
    change IsClosed {A : Endom n | 0≤⟪A u,u⟫}
    apply isClosed_le <;> fun_prop

/-- Given a closed graph of feasible positive pairs at continuous attained cost,
the smallest optimal first coordinate is lower semicontinuous; the budget
identity recovers the second one. -/
theorem select_positive_pair [MeasurableSpace X] [BorelSpace X]
    (G : Set (X×(ℝ×ℝ))) (closed : IsClosed G) (U V value : X → ℝ)
    (cu : Continuous U) (cv : Continuous V) (cc : Continuous value)
    (pu : ∀ x, 0<U x) (pv : ∀ x, 0<V x) (existsPair : ∀ x, ∃ z, (x,z)∈G)
    (cost : ∀ x (z : ℝ×ℝ), (x,z)∈G → 0≤z.1 ∧ 0≤z.2 ∧ z.1*U x+z.2*V x=value x) :
    ∃ a b : X → ℝ, LowerSemicontinuous a ∧ Measurable a ∧ Measurable b ∧
      ∀ x, (x,(a x,b x))∈G ∧ (∀ z, (x,z)∈G → a x≤z.1) ∧ b x=(value x-a x*U x)/V x := by
  let A (x) := value x/U x
  let B (x) := value x/V x
  have ca : Continuous A := cc.div cu (fun x => (pu x).ne')
  have cb : Continuous B := cc.div cv (fun x => (pv x).ne')
  have rect x z (mem : (x,z)∈G) : z∈Icc 0 (A x) ×ˢ Icc 0 (B x) := by
    obtain ⟨ha,hb,h⟩ := cost x z mem
    exact ⟨⟨ha,(le_div_iff₀ (pu x)).mpr (by linarith [mul_nonneg hb (pv x).le])⟩,
      ⟨hb,(le_div_iff₀ (pv x)).mpr (by linarith [mul_nonneg ha (pu x).le])⟩⟩
  have bounds (x : X) : ∃ C : Set (ℝ×ℝ), IsCompact C ∧
      ∀ᶠ y in 𝓝 x, ∀ z, (y,z)∈G → z∈C := by
    refine ⟨Icc 0 (A x+1) ×ˢ Icc 0 (B x+1),isCompact_Icc.prod isCompact_Icc,?_⟩
    filter_upwards [ca.continuousAt.eventually_lt_const (by linarith : A x < A x+1),
      cb.continuousAt.eventually_lt_const (by linarith : B x < B x+1)] with y ha hb z hz
    obtain ⟨⟨l,u⟩,⟨r,v⟩⟩ := rect y z hz
    exact ⟨⟨l,u.trans ha.le⟩,⟨r,v.trans hb.le⟩⟩
  have mins (x : X) : ∃ z : ℝ×ℝ, (x,z)∈G ∧ ∀ w, (x,w)∈G → z.1≤w.1 := by
    let F := {z : ℝ×ℝ | (x,z)∈G}
    have hc : IsClosed F := closed.preimage (continuous_const.prodMk continuous_id)
    have compact : IsCompact F := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc (rect x)
    exact compact.exists_isMinOn (existsPair x) continuous_fst.continuousOn
  choose z hz least using mins
  let a (x : X) := (z x).1
  have minval x : IsLeast ((fun q : X×(ℝ×ℝ) => q.2.1) '' ({x} ×ˢ univ ∩ G)) (a x) := by
    refine ⟨⟨(x,z x),⟨⟨rfl,mem_univ _⟩,hz x⟩,rfl⟩,?_⟩
    rintro _ ⟨⟨y,w⟩,⟨⟨h,_⟩,hw⟩,rfl⟩
    change y=x at h; subst y; exact least x w hw
  obtain ⟨lsc,ma⟩ := smallest_multiplier G closed bounds a minval
  have formula x : (z x).2=(value x-a x*U x)/V x := by
    apply (eq_div_iff (pv x).ne').mpr
    have h := (cost x _ (hz x)).2.2
    dsimp [a]; linarith
  refine ⟨a,fun x => (z x).2,lsc,ma,?_,fun x => ⟨hz x,least x,formula x⟩⟩
  simp_rw [formula]
  exact (cc.measurable.sub (ma.mul cu.measurable)).div cv.measurable

theorem continuous_compose {r s t : ℕ} :
    Continuous fun q : (Space s →L[ℝ] Space t)×(Space r →L[ℝ] Space s) => q.1.comp q.2 := by
  change Continuous fun q : (Space s →L[ℝ] Space t)×(Space r →L[ℝ] Space s) =>
    ContinuousLinearMap.compL ℝ (Space r) (Space s) (Space t) q.1 q.2
  fun_prop

private theorem continuous_gram {r s : ℕ} (Z : X → Space r →L[ℝ] Space s) (h : Continuous Z) :
    Continuous fun x => (Z x).adjoint.comp (Z x) :=
  continuous_compose.comp (((ContinuousLinearMap.adjoint.continuous).comp h).prodMk h)

/-- Joint Borel choice from the actual optimal pairs of Lemma A.2. -/
theorem measurable_optimal_pair [MeasurableSpace X] [BorelSpace X]
    (W : X → Endom n) (O : X → Space n →L[ℝ] Space m) (T : X → Space n →L[ℝ] Space p)
    (R ν : X → ℝ) (cw : Continuous W) (co : Continuous O) (ct : Continuous T)
    (cr : Continuous R) (cn : Continuous ν) (hw : ∀ x, (W x).IsPositive)
    (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫) (hr : ∀ x, 0<R x) (hn : ∀ x, 0<ν x) (d : 0<n) :
    let v (x : X) := risk {u | ⟪u,W x u⟫≤(R x)^2} (O x) (T x) (ν x)^2
    let feasible (x : X) (a b : ℝ) := 0≤a ∧ 0≤b ∧
      (a • W x+b • (O x).adjoint.comp (O x)-(T x).adjoint.comp (T x)).IsPositive ∧
      a*(R x)^2+b*(ν x)^2=v x
    ∃ a b : X → ℝ, LowerSemicontinuous a ∧ Measurable a ∧ Measurable b ∧
      ∀ x, feasible x (a x) (b x) ∧ (∀ i j, feasible x i j → a x ≤ i) ∧ b x=(v x-a x*(R x)^2)/(ν x)^2 := by
  intro v feasible
  have cc : Continuous v := continuous_squared_risk W O T R ν cw co ct cr cn hw pd hr hn d
  let G := {q : X×(ℝ×ℝ) | feasible q.1 q.2.1 q.2.2}
  have closed : IsClosed G := by
    dsimp [G,feasible]
    simp only [ofPred_and]
    refine (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter ?_
    refine (isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter ?_
    apply IsClosed.inter
    · apply positive_operator_closed.preimage
      exact (((continuous_fst.comp continuous_snd).smul (cw.comp continuous_fst)).add
        ((continuous_snd.comp continuous_snd).smul ((continuous_gram O co).comp continuous_fst))).sub
          ((continuous_gram T ct).comp continuous_fst)
    · apply isClosed_eq _ (cc.comp continuous_fst); fun_prop
  have ex x : ∃ z, (x,z)∈G := by
    obtain ⟨a,b,ha,hb,dom,hval,_⟩ := Ellipsoid.positive_noise_decoder (W x) (O x) (T x) (hw x) (pd x) (hr x) (hn x)
    have eq := (Ellipsoid.ellipsoid_risk_squared (W x) (O x) (T x) (hw x) (pd x) (hr x) (hn x).le).2
    exact ⟨(a,b),ha,hb,dom,hval.csInf_eq.symm.trans eq.symm⟩
  obtain ⟨a,b,l,ma,mb,h⟩ := select_positive_pair G closed _ _ v (cr.pow 2) (cn.pow 2) cc
    (fun x => sq_pos_of_pos (hr x)) (fun x => sq_pos_of_pos (hn x)) ex
    (fun _ _ mem => ⟨mem.1,mem.2.1,mem.2.2.2⟩)
  exact ⟨a,b,l,ma,mb,fun x => ⟨(h x).1,fun i j hz => (h x).2.1 (i,j) hz,(h x).2.2⟩⟩

end Paper.Reporting
