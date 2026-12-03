import Paper.MeasurableFrames
import Paper.TargetSelectionTransfer

/-! Measurable spectral parameters and selectable target columns for the
actual recovery and optimal-design formulas. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Set Target
open scoped RealInnerProductSpace
attribute [local instance] opMeasurable opBorel
variable {X : Type*} [MeasurableSpace X] {n m : ℕ}

set_option maxHeartbeats 1200000 in
theorem measurable_rank_one {r s : ℕ} {u : X → Space r} {v : X → Space s}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun x => InnerProductSpace.rankOne ℝ (u x) (v x) := by
  have h : Continuous (fun z : Space r×Space s => InnerProductSpace.rankOne ℝ z.1 z.2) :=
    (InnerProductSpace.rankOne ℝ (E:=Space r) (F:=Space s)).continuous₂
  change Measurable ((fun z : Space r×Space s => InnerProductSpace.rankOne ℝ z.1 z.2) ∘
    (fun x => (u x,v x)))
  exact h.measurable.comp (hu.prodMk hv)

theorem measurable_columns {b : X → Fin n → Space n} (hb : ∀ x, Orthonormal ℝ (b x))
    (mb : ∀ i, Measurable fun x => b x i) (k : Fin n) :
    Measurable fun x => (leadingColumns (hb x) k).toContinuousLinearMap := by
  let e := EuclideanSpace.basisFun (Fin (k.val+1)) ℝ
  let j (i : Fin (k.val+1)) := ((Finset.Iic k).orderIsoOfFin (Fin.card_Iic k) i).val
  let f (x : X) := ∑ i, InnerProductSpace.rankOne ℝ (b x (j i)) (e i)
  have eq (x) : (leadingColumns (hb x) k).toContinuousLinearMap=f x := by
    apply ContinuousLinearMap.coe_injective; apply e.toBasis.ext
    intro i
    change leadingColumns (hb x) k (e i)=(∑ l, InnerProductSpace.rankOne ℝ (b x (j l)) (e l)) (e i)
    rw [show leadingColumns (hb x) k (e i)=b x (j i) from frameColumns_basis ..,sum_apply]
    simp [InnerProductSpace.rankOne_apply,orthonormal_iff_ite.mp e.orthonormal,ite_smul]
  simp_rw [eq]; apply Finset.measurable_sum
  intro i _; exact measurable_rank_one (mb (j i)) measurable_const

theorem measurable_symmetric_frame (W : X → Endom n) (mw : Measurable W) (hw : ∀ x, (W x).IsSymmetric) :
    ∃ b : X → Fin n → Space n, (∀ i, Measurable fun x => b x i) ∧
      ∀ x, OrderedFrame (W x) (b x) (eigenvalue (W x) (hw x)) := by
  let S := {A : Endom n // A.IsSymmetric}
  obtain ⟨f,mf,fr⟩ := measurable_ordered_frame (fun A : S => A.val) continuous_subtype_val (fun A => A.property)
  let g (x : X) : S := ⟨W x,hw x⟩
  have h : Measurable g := mw.subtype_mk
  exact ⟨fun x => f (g x),fun i => (mf i).comp h,fun x => fr _⟩

theorem measurable_ellipsoid_parameters (b : X → Fin n → Space n) (a : X → Fin n → ℝ)
    (mb : ∀ i, Measurable fun x => b x i) (ma : ∀ i, Measurable fun x => a x i)
    (k : Fin n) (δ M : X → ℝ) (md : Measurable δ) (mm : Measurable M) :
    let D (x) := spectralDeficit (b x) (a x) k
    let B (x) := ellipsoidBeta (a x) k (δ x)
    Measurable D ∧ Measurable B ∧ Measurable (fun x => recoveryWeight (D x) (B x) (δ x)) ∧
      Measurable (fun x => recoveryRadius (B x) (M x)) := by
  intro D B
  have mD : Measurable D := by
    change Measurable fun x => ∑ i, max (a x k-a x i) 0 • InnerProductSpace.rankOne ℝ (b x i) (b x i)
    apply Finset.measurable_sum; intro i _
    exact (((ma k).sub (ma i)).max measurable_const).smul (measurable_rank_one (mb i) (mb i))
  have count : Measurable (fun x => (ellipsoidDeep (a x) k (δ x)).card) := by
    classical
    simp only [ellipsoidDeep,Finset.card_filter]
    apply Finset.measurable_sum; intro i _
    exact Measurable.ite (measurableSet_lt (ma i) ((ma k).sub md)) measurable_const measurable_const
  have mB : Measurable B := by
    change Measurable fun x => 1+Sylvester.beta (min (ellipsoidDeep (a x) k (δ x)).card (k.val+1))
    exact measurable_const.add ((measurable_of_countable Sylvester.beta).comp (count.min measurable_const))
  refine ⟨mD,mB,?_,?_⟩
  · have adj := ContinuousLinearMap.adjoint.continuous.measurable.comp mD
    exact measurable_const.add (((measurable_const.mul mB).mul (md.pow_const 2)).inv.smul (measurable_compose adj mD))
  · exact mm.mul (Real.continuous_sqrt.measurable.comp (measurable_const.add (mB.div_const _)))

theorem measurable_target_at_positive_noise [TopologicalSpace X] [BorelSpace X]
    (W : X → Endom n) (O : X → Space n →L[ℝ] Space m) (R ε : X → ℝ) (k : Fin n)
    (cw : Continuous W) (co : Continuous O) (cr : Continuous R) (ce : Continuous ε)
    (hw : ∀ x, (W x).IsPositive) (hr : ∀ x, 0<R x) (he : ∀ x, 0<ε x) :
    ∃ θ : X → ℝ, Measurable θ ∧ (∀ x, θ x∈Icc 0 1 ∧
      IsMaxOn (pencilEigenvalue (W x) (O x) (hw x) (R x) (ε x) k) (Icc 0 1) (θ x) ∧
      ∀ u∈Icc 0 1, IsMaxOn (pencilEigenvalue (W x) (O x) (hw x) (R x) (ε x) k) (Icc 0 1) u → θ x≤u) ∧
      ∃ (b : X → Fin n → Space n) (fr : ∀ x, OrderedFrame (pencil (W x) (O x) (R x) (ε x) (θ x))
        (b x) (pencilEigenvalue (W x) (O x) (hw x) (R x) (ε x) · (θ x))),
        (∀ i, Measurable fun x => b x i) ∧ Measurable (fun x => (leadingColumns (fr x).1 k).toContinuousLinearMap) := by
  let P (z : X×ℝ) := pencil (W z.1) (O z.1) (R z.1) (ε z.1) z.2
  have cp : Continuous P := by
    have gram : Continuous (fun z : X×ℝ => (O z.1).adjoint.comp (O z.1)) :=
      continuous_compose.comp (((ContinuousLinearMap.adjoint.continuous.comp co).comp continuous_fst).prodMk (co.comp continuous_fst))
    exact ((continuous_snd.div ((cr.comp continuous_fst).pow 2) (fun z => pow_ne_zero 2 (hr z.1).ne')).smul
      (cw.comp continuous_fst)).add (((continuous_const.sub continuous_snd).div
        ((ce.comp continuous_fst).pow 2) (fun z => pow_ne_zero 2 (he z.1).ne')).smul gram)
  have hs (z : X×ℝ) : (P z).IsSymmetric := pencil_symmetric _ _ (hw z.1) _ _ _
  obtain ⟨θ,_,mθ,optimal⟩ := least_maximizer (fun x => pencilEigenvalue (W x) (O x) (hw x) (R x) (ε x) k)
    (continuous_eigenvalue P cp hs k)
  obtain ⟨b,mb,fr⟩ := measurable_symmetric_frame (fun x => P (x,θ x))
    (cp.measurable.comp (measurable_id.prodMk mθ)) (fun x => hs _)
  exact ⟨θ,mθ,optimal,b,fr,mb,measurable_columns (fun x => (fr x).1) mb k⟩
end Paper.Reporting
