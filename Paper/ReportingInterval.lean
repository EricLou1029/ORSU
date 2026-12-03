import Paper.ReportingFibers
import Paper.Reporting

/-! Borel two-sided scalar reports and their simultaneous coverage in Appendix I. -/
noncomputable section
namespace Paper.Reporting
open Set ScalarPrice MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X]
variable {n m : ℕ}

/-- The reported endpoints depend on the measured parameter and datum. -/
structure IntervalReport (X : Type*) [MeasurableSpace X] where
  lower : X → ℝ
  upper : X → ℝ
  measurable_lower : Measurable lower
  measurable_upper : Measurable upper

def IntervalReport.midpoint (I : IntervalReport X) (x : X) := (I.lower x+I.upper x)/2
def IntervalReport.halfWidth (I : IntervalReport X) (x : X) := (I.upper x-I.lower x)/2

theorem IntervalReport.measurable_midpoint (I : IntervalReport X) : Measurable I.midpoint :=
  (I.measurable_lower.add I.measurable_upper).div_const 2

theorem IntervalReport.measurable_halfWidth (I : IntervalReport X) : Measurable I.halfWidth :=
  (I.measurable_upper.sub I.measurable_lower).div_const 2

/-- Both actual scalar extrema, their enlargement, the empty-data fallback, and the
width and midpoint guarantees for the same Borel report. -/
theorem ellipsoid_scalar_interval [TopologicalSpace X] [BorelSpace X]
    (W : X → Endom n) (R ν κ M : X → ℝ) (O : X → Space n →L[ℝ] Space m) (y : X → Space m)
    (ℓ : X → Space n →L[ℝ] ℝ)
    (cw : Continuous W) (cr : Continuous R) (cn : Continuous ν) (co : Continuous O)
    (cy : Continuous y) (cl : Continuous ℓ) (mk : Measurable κ) (mm : Measurable M)
    (hw : ∀ x, (W x).IsSymmetric) (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫)
    (hr : ∀ x, 0≤R x) (d : 0<n) :
    let S (x : X) := {u : Space n | ⟪u,W x u⟫≤(R x)^2}
    let F (x : X) := S x ∩ {u | ‖O x u-y x‖≤ν x}
    let D := {x : X | (F x).Nonempty}
    IsClosed D ∧ ∃ I : IntervalReport X, Measurable I.midpoint ∧ Measurable I.halfWidth ∧
      (∀ x∈D, ∃ a b : ℝ, IsLeast (ℓ x '' F x) a ∧ IsGreatest (ℓ x '' F x) b ∧
        I.lower x=a-‖ℓ x‖*κ x ∧ I.upper x=b+‖ℓ x‖*κ x ∧
        I.halfWidth x≤VectorRisk.risk (S x) (O x) (ℓ x) (ν x)+‖ℓ x‖*κ x) ∧
      (∀ x∉D, I.lower x= -(M x*‖ℓ x‖) ∧ I.upper x=M x*‖ℓ x‖ ∧ I.midpoint x=0 ∧ I.halfWidth x=M x*‖ℓ x‖) ∧
      ∀ x z v, v∈F x → ‖z-v‖≤κ x →
        ℓ x z∈Icc (I.lower x) (I.upper x) ∧ |I.midpoint x-ℓ x z|≤I.halfWidth x := by
  classical
  intro S F D
  obtain ⟨closed,h,mh,_,hi,_⟩ := ellipsoid_scalar_endpoint W R ν O y ℓ (fun _ => 0)
    cw cr cn co cy cl measurable_const hw pd hr d
  obtain ⟨_,g,mg,_,negHi,_⟩ := ellipsoid_scalar_endpoint W R ν O y (fun x => -ℓ x) (fun _ => 0)
    cw cr cn co cy cl.neg measurable_const hw pd hr d
  change IsClosed D at closed
  let I : IntervalReport X := {
    lower := D.piecewise (fun x => -g x-‖ℓ x‖*κ x) (fun x => -(M x*‖ℓ x‖))
    upper := D.piecewise (fun x => h x+‖ℓ x‖*κ x) (fun x => M x*‖ℓ x‖)
    measurable_lower := Measurable.piecewise closed.measurableSet
      (mg.neg.sub (cl.norm.measurable.mul mk)) (mm.mul cl.norm.measurable).neg
    measurable_upper := Measurable.piecewise closed.measurableSet
      (mh.add (cl.norm.measurable.mul mk)) (mm.mul cl.norm.measurable) }
  have good x (hx : x∈D) :
      IsLeast (ℓ x '' F x) (-g x) ∧ IsGreatest (ℓ x '' F x) (h x) ∧
      I.lower x= -g x-‖ℓ x‖*κ x ∧ I.upper x=h x+‖ℓ x‖*κ x := by
    have negGreat : IsGreatest ((-ℓ x) '' F x) (g x) := negHi x hx
    obtain ⟨v,hv,ev⟩ := negGreat.1
    change -(ℓ x v)=g x at ev
    refine ⟨⟨⟨v,hv,by linarith⟩,?_⟩,hi x hx,by simp [I,hx],by simp [I,hx]⟩
    rintro _ ⟨w,hw,rfl⟩
    have t : -(ℓ x w)≤g x := negGreat.2 ⟨w,hw,rfl⟩
    linarith
  have width x (hx : x∈D) :
      I.halfWidth x≤VectorRisk.risk (S x) (O x) (ℓ x) (ν x)+‖ℓ x‖*κ x ∧
      ∀ z v, v∈F x → ‖z-v‖≤κ x →
        ℓ x z∈Icc (I.lower x) (I.upper x) ∧ |I.midpoint x-ℓ x z|≤I.halfWidth x := by
    obtain ⟨low,high,lo,up⟩ := good x hx
    have eq : S x ∩ {u | ‖y x-O x u‖≤ν x}=F x := by
      ext u
      simp only [F,mem_inter_iff,mem_ofPred_eq,norm_sub_rev (y x) (O x u)]
    obtain ⟨a,b,al,bu,w,cov⟩ := scalar_interval (Quadratic.isCompact_sublevel (W x) (pd x) _)
      (O x) (ℓ x) (ν x) (κ x) (y x) (eq ▸ (show (F x).Nonempty from hx))
    change IsLeast (ℓ x '' (S x ∩ {v | ‖y x-O x v‖≤ν x})) a at al
    change IsGreatest (ℓ x '' (S x ∩ {v | ‖y x-O x v‖≤ν x})) b at bu
    rw [eq] at al bu
    obtain rfl := al.unique low
    obtain rfl := bu.unique high
    refine ⟨?_,?_⟩
    · change (I.upper x-I.lower x)/2≤_
      rw [lo,up]
      exact w
    · intro z v hv dif
      obtain ⟨inside,mid⟩ := cov z v hv.1 (by rw [norm_sub_rev (y x) (O x v)]; exact hv.2) dif
      refine ⟨by simpa only [lo,up] using inside,?_⟩
      simpa only [IntervalReport.midpoint,IntervalReport.halfWidth,lo,up,
        show -g x-‖ℓ x‖*κ x+(h x+‖ℓ x‖*κ x) = -g x+h x by ring,
        show (h x+‖ℓ x‖*κ x-(-g x-‖ℓ x‖*κ x))/2 = (h x- -g x)/2+‖ℓ x‖*κ x by ring] using mid
  refine ⟨closed,I,I.measurable_midpoint,I.measurable_halfWidth,?_,?_,?_⟩
  · intro x hx
    obtain ⟨l,u,lo,up⟩ := good x hx
    exact ⟨_,_,l,u,lo,up,(width x hx).1⟩
  · intro x hx
    simp [I,IntervalReport.midpoint,IntervalReport.halfWidth,hx]
  · intro x z v hv
    exact (width x ⟨v,hv⟩).2 z v hv

/-- A single Borel endpoint construction works simultaneously for all parameter values
selected on a common archive and physical event. Parameters may include the rank and datum. -/
theorem ellipsoid_simultaneous_intervals [TopologicalSpace X] [BorelSpace X]
    {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A P : Set Ω} (ha : MeasurableSet A) (hp : MeasurableSet P) {α β : ℝ}
    (archive : 1-α≤μ.real A) (physical : 1-β≤μ.real P)
    (W : X → Endom n) (R ν κ M : X → ℝ) (O : X → Space n →L[ℝ] Space m) (y : X → Space m)
    (ℓ : X → Space n →L[ℝ] ℝ)
    (cw : Continuous W) (cr : Continuous R) (cn : Continuous ν) (co : Continuous O)
    (cy : Continuous y) (cl : Continuous ℓ) (mk : Measurable κ) (mm : Measurable M)
    (hw : ∀ x, (W x).IsSymmetric) (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫)
    (hr : ∀ x, 0≤R x) (d : 0<n) (param : Ω → J → X) (state : Ω → Space n)
    (feasible : ∀ ω∈A, ω∈P → ∀ i, let x := param ω i
      ∃ v : Space n, ⟪v,W x v⟫≤(R x)^2 ∧ ‖O x v-y x‖≤ν x ∧ ‖state ω-v‖≤κ x)
    (choose : Ω → J) :
    ∃ I : IntervalReport X, Measurable I.midpoint ∧ Measurable I.halfWidth ∧
      max 0 (1-α-β)≤μ.real (A∩P) ∧
      ∀ ω∈A∩P,
        let covered (i : J) :=
          let x := param ω i
          ℓ x (state ω)∈Icc (I.lower x) (I.upper x) ∧
          |I.midpoint x-ℓ x (state ω)|≤I.halfWidth x ∧
          I.halfWidth x≤VectorRisk.risk {u : Space n | ⟪u,W x u⟫≤(R x)^2} (O x) (ℓ x) (ν x)+‖ℓ x‖*κ x
        (∀ i, covered i) ∧ covered (choose ω) := by
  obtain ⟨_,I,mmid,mwidth,width,_,cov⟩ := ellipsoid_scalar_interval W R ν κ M O y ℓ
    cw cr cn co cy cl mk mm hw pd hr d
  let covered (ω : Ω) (i : J) := let x := param ω i
    ℓ x (state ω)∈Icc (I.lower x) (I.upper x) ∧
    |I.midpoint x-ℓ x (state ω)|≤I.halfWidth x ∧
    I.halfWidth x≤VectorRisk.risk {u : Space n | ⟪u,W x u⟫≤(R x)^2} (O x) (ℓ x) (ν x)+‖ℓ x‖*κ x
  have all ω (ha : ω∈A) (hp : ω∈P) (i : J) : covered ω i := by
    obtain ⟨v,hv,noise,dif⟩ := feasible ω ha hp i
    have mem : v∈{u : Space n | ⟪u,W (param ω i) u⟫≤(R (param ω i))^2} ∩
      {u | ‖O (param ω i) u-y (param ω i)‖≤ν (param ω i)} := ⟨hv,noise⟩
    obtain ⟨inside,mid⟩ := cov _ _ v mem dif
    obtain ⟨_,_,_,_,_,_,bound⟩ := width _ ⟨v,mem⟩
    exact ⟨inside,mid,bound⟩
  obtain ⟨prob,picked⟩ := simultaneous μ ha hp archive physical covered all choose
  exact ⟨I,mmid,mwidth,prob,fun ω h => ⟨all ω h.1 h.2,picked ω h⟩⟩
/-- A jointly measurable family of parameters can be evaluated at a
data-dependent candidate without losing measurability of the actual report. -/
theorem IntervalReport.measurable_selected {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    (I : IntervalReport X) (param : Ω → J → X) (choose : Ω → J)
    (mp : Measurable (fun z : Ω×J => param z.1 z.2)) (mc : Measurable choose) :
    Measurable (fun ω => I.lower (param ω (choose ω))) ∧
    Measurable (fun ω => I.upper (param ω (choose ω))) ∧
    Measurable (fun ω => I.midpoint (param ω (choose ω))) ∧
    Measurable (fun ω => I.halfWidth (param ω (choose ω))) := by
  have m : Measurable (fun ω => param ω (choose ω)) := mp.comp (measurable_id.prodMk mc)
  exact ⟨I.measurable_lower.comp m,I.measurable_upper.comp m,I.measurable_midpoint.comp m,I.measurable_halfWidth.comp m⟩
end Paper.Reporting
