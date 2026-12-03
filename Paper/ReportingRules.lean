import Paper.ReportingTargets
import Paper.ReportingRoot

/-! Composing the Borel choices with data-dependent model parameters, including
selected target subspaces. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Set Target Ellipsoid VectorRisk
open scoped RealInnerProductSpace
attribute [local instance] opMeasurable opBorel
variable {X : Type*} [MeasurableSpace X] {n m p : ℕ}

private abbrev ModelParameters (n m p : ℕ) :=
  Endom n × (Space n →L[ℝ] Space m) × (Space n →L[ℝ] Space p) × ℝ × ℝ

private abbrev PositiveParameters (n m p : ℕ) := {q : ModelParameters n m p //
  q.1.IsPositive ∧ (∀ u, u≠0 → 0<⟪u,q.1 u⟫) ∧ 0<q.2.2.2.1 ∧ 0<q.2.2.2.2}

theorem borel_minimax_positive (W : X → Endom n) (O : X → Space n →L[ℝ] Space m)
    (T : X → Space n →L[ℝ] Space p) (R ν : X → ℝ) (mw : Measurable W) (mo : Measurable O)
    (mt : Measurable T) (mr : Measurable R) (mn : Measurable ν) (hw : ∀ x, (W x).IsPositive)
    (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫) (hr : ∀ x, 0<R x) (hn : ∀ x, 0<ν x) (d : 0<n) :
    ∃ L : X → Space m →L[ℝ] Space p, Measurable L ∧ ∀ x,
      let K := {u | ⟪u,W x u⟫≤(R x)^2}
      bounds K (O x) (T x) (ν x) (L x) (risk K (O x) (T x) (ν x)) := by
  let S := PositiveParameters n m p
  let P (x : X) : S := ⟨(W x,O x,T x,R x,ν x),hw x,pd x,hr x,hn x⟩
  have mp : Measurable P := (mw.prodMk (mo.prodMk (mt.prodMk (mr.prodMk mn)))).subtype_mk
  let W' (z : S) := z.val.1
  let O' (z : S) := z.val.2.1
  let T' (z : S) := z.val.2.2.1
  let R' (z : S) := z.val.2.2.2.1
  let N' (z : S) := z.val.2.2.2.2
  have cW : Continuous W' := continuous_fst.comp continuous_subtype_val
  have cO : Continuous O' := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have cT : Continuous T' := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have cR : Continuous R' := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have cN : Continuous N' := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  obtain ⟨a,b,_,ma,mb,h⟩ := measurable_optimal_pair W' O' T' R' N' cW cO cT cR cN
    (fun z => z.property.1) (fun z => z.property.2.1) (fun z => z.property.2.2.1) (fun z => z.property.2.2.2) d
  refine ⟨fun x => quadraticDecoder (a (P x) • W x) (O x) (T x) (b (P x)),
    measurable_quadraticDecoder W O T _ _ mw mo mt (ma.comp mp) (mb.comp mp),?_⟩
  intro x
  obtain ⟨⟨ha,hb,dom,eq⟩,_,_⟩ := h (P x)
  apply optimal_rule_of_minimizing_pair _ _ _ (hw x) (pd x) (hr x) (hn x).le ha hb dom
  obtain ⟨_,_,_,_,_,min,_⟩ := positive_noise_decoder (W x) (O x) (T x) (hw x) (pd x) (hr x) (hn x)
  have val := (ellipsoid_risk_squared (W x) (O x) (T x) (hw x) (pd x) (hr x) (hn x).le).2
  convert min using 1
  exact eq.trans (val.trans min.csInf_eq)

theorem borel_minimax_zero (W : X → Endom n) (O : X → Space n →L[ℝ] Space m)
    (T : X → Space n →L[ℝ] Space p) (R : X → ℝ) (mw : Measurable W) (mo : Measurable O)
    (mt : Measurable T) (hw : ∀ x, (W x).IsPositive) (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫)
    (hr : ∀ x, 0<R x) :
    ∃ L : X → Space m →L[ℝ] Space p, Measurable L ∧ ∀ x,
      let K := {u | ⟪u,W x u⟫≤(R x)^2}
      bounds K (O x) (T x) 0 (L x) (risk K (O x) (T x) 0) := by
  let S := {q : Endom n × (Space n →L[ℝ] Space m) × (Space n →L[ℝ] Space p) //
    q.1.IsPositive ∧ ∀ u, u≠0 → 0<⟪u,q.1 u⟫}
  let P (x : X) : S := ⟨(W x,O x,T x),hw x,pd x⟩
  have mp : Measurable P := (mw.prodMk (mo.prodMk mt)).subtype_mk
  have ms := measurable_zero_noise_decoder (fun z : S => z.val.1) (fun z => z.val.2.1) (fun z => z.val.2.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).measurable
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).measurable (fun z => z.property.1) (fun z => z.property.2)
  exact ⟨_,ms.comp mp,fun x => (zero_noise_decoder (W x) (O x) (T x) (hw x) (pd x) (hr x)).2⟩

/-- One Borel minimax rule across the two noise strata. -/
theorem borel_minimax (W : X → Endom n) (O : X → Space n →L[ℝ] Space m)
    (T : X → Space n →L[ℝ] Space p) (R ν : X → ℝ) (mw : Measurable W) (mo : Measurable O)
    (mt : Measurable T) (mr : Measurable R) (mn : Measurable ν) (hw : ∀ x, (W x).IsPositive)
    (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫) (hr : ∀ x, 0<R x) (hn : ∀ x, 0≤ν x) (d : 0<n) :
    ∃ L : X → Space m →L[ℝ] Space p, Measurable L ∧ ∀ x,
      let K := {u | ⟪u,W x u⟫≤(R x)^2}
      bounds K (O x) (T x) (ν x) (L x) (risk K (O x) (T x) (ν x)) := by
  classical
  let D := {x : X | 0<ν x}
  obtain ⟨f,mf,ok⟩ := borel_minimax_positive (fun z : D => W z) (fun z => O z) (fun z => T z)
    (fun z => R z) (fun z => ν z) (mw.comp measurable_subtype_coe) (mo.comp measurable_subtype_coe)
    (mt.comp measurable_subtype_coe) (mr.comp measurable_subtype_coe) (mn.comp measurable_subtype_coe)
    (fun z => hw z) (fun z => pd z) (fun z => hr z) (fun z => z.property) d
  obtain ⟨g,mg,zero⟩ := borel_minimax_zero W O T R mw mo mt hw pd hr
  have md : MeasurableSet D := measurableSet_lt measurable_const mn
  refine ⟨fun x => if h : x∈D then f ⟨x,h⟩ else g x,
    mf.dite (g := fun z : ↥(Dᶜ : Set X) => g z) (mg.comp measurable_subtype_coe) md,?_⟩
  intro x
  by_cases hx : x∈D
  · simpa only [dif_pos hx] using ok ⟨x,hx⟩
  · have z : ν x=0 := le_antisymm (not_lt.mp hx) (hn x)
    simpa only [dif_neg hx,z] using zero x
theorem measurable_target_at_zero_noise (W : X → Endom n) (O : X → Space n →L[ℝ] Space m)
    (mw : Measurable W) (mo : Measurable O) (hw : ∀ x, (W x).IsPositive)
    (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫) (k : Fin n) :
    let cov (x : X) := noiselessCovariance (W x) (O x) (hw x) (pd x)
    ∃ (b : X → Fin n → Space n) (a : X → Fin n → ℝ) (fr : ∀ x, AscendingFrame (cov x) (b x) (a x)),
      (∀ i, Measurable fun x => b x i) ∧ Measurable (fun x => (leadingColumns (fr x).1 k).toContinuousLinearMap) := by
  intro cov
  let J (x : X) := (positiveRoot (W x) (hw x) (pd x)).symm.toContinuousLinearMap
  have mj := measurable_inverse_root W mw hw pd
  have mb := measurable_compose mo mj
  have ms : Measurable cov := measurable_compose mj (measurable_compose
    (measurable_const.sub (measurable_compose (measurable_pinv.comp mb) mb)) mj)
  have sym (x : X) : (cov x).IsSymmetric := by
    let Z := (J x).comp (whitenedKernel (W x) (O x) (hw x) (pd x))
    have e : Z.comp Z.adjoint=cov x := noiselessCovariance_gram (W x) (O x) (hw x) (pd x)
    rw [←e]; exact Z.isPositive_self_comp_adjoint.isSymmetric
  obtain ⟨b,mb,fr⟩ := measurable_symmetric_frame cov ms sym
  let c (x : X) (i : Fin n) := b x i.rev
  let a (x : X) (i : Fin n) := eigenvalue (cov x) (sym x) i.rev
  have asc (x : X) : AscendingFrame (cov x) (c x) (a x) :=
    ⟨(fr x).1.comp Fin.rev Fin.rev_injective,fun _ _ h => (fr x).2.1 (Fin.rev_le_rev.mpr h),fun i => (fr x).2.2 i.rev⟩
  exact ⟨c,a,asc,fun i => mb i.rev,measurable_columns (fun x => (asc x).1) (fun i => mb i.rev) k⟩
end Paper.Reporting
