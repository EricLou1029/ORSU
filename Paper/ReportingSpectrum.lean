import Paper.TargetSelection
import Paper.RayRisk

/-! Ordered eigenvalues, multiplicities, and the least maximizing pencil parameter
in Appendix I. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Set Target
open scoped Topology RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

theorem continuous_eigenvalue (W : X → Endom n) (cw : Continuous W)
    (hw : ∀ x, (W x).IsSymmetric) (k : Fin n) :
    Continuous fun x => eigenvalue (W x) (hw x) k := by
  let S := {A : Endom n // A.IsSymmetric}
  let f (A : S) := eigenvalue A.val A.property k
  have lip : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro A B
    simp only [NNReal.coe_one,one_mul]
    change |eigenvalue A.val A.property k-eigenvalue B.val B.property k| ≤ dist A.val B.val
    rw [dist_eq_norm]
    exact orderedFrame_weyl (canonical_frame A.val A.property) (canonical_frame B.val B.property) k
  exact lip.continuous.comp (cw.subtype_mk hw)

theorem measurable_threshold_count [MeasurableSpace X] [BorelSpace X]
    (W : X → Endom n) (cw : Continuous W) (hw : ∀ x, (W x).IsSymmetric)
    (c : X → ℝ) (hc : Measurable c) :
    Measurable fun x => (Finset.univ.filter (fun k => c x≤eigenvalue (W x) (hw x) k)).card := by
  classical
  simp only [Finset.card_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_le hc (continuous_eigenvalue W cw hw i).measurable)
    measurable_const measurable_const

/-- On a compact search interval, the set where the least optimizer is at most
a fixed threshold is closed. This handles ties among optimizers. -/
theorem least_maximizer [MeasurableSpace X] [BorelSpace X] (f : X → ℝ → ℝ)
    (cf : Continuous (fun q : X×ℝ => f q.1 q.2)) :
    ∃ θ : X → ℝ, LowerSemicontinuous θ ∧ Measurable θ ∧
      ∀ x, θ x∈Icc 0 1 ∧ IsMaxOn (f x) (Icc 0 1) (θ x) ∧
        ∀ u∈Icc 0 1, IsMaxOn (f x) (Icc 0 1) u → θ x≤u := by
  let I := Icc (0:ℝ) 1
  let v (x : X) := sSup (f x '' I)
  have cv : Continuous v := isCompact_Icc.continuous_sSup cf
  let G := {q : X×ℝ | q.2∈I ∧ f q.1 q.2=v q.1}
  have closed : IsClosed G := (isClosed_Icc.preimage continuous_snd).inter
    (isClosed_eq cf (cv.comp continuous_fst))
  have fx (x : X) : Continuous (f x) := cf.comp (continuous_const.prodMk continuous_id)
  have ex x : ∃ u∈I, f x u=v x := by
    obtain ⟨u,hu,h,_⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
      (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) (fx x).continuousOn
    exact ⟨u,hu,h.symm⟩
  have opts x u (hu : u∈I) : f x u=v x ↔ IsMaxOn (f x) I u := by
    obtain ⟨w,hw,h⟩ := ex x
    have upper y (hy : y∈I) : f x y≤v x := le_csSup
      ((isCompact_Icc.image (fx x)).bddAbove) ⟨y,hy,rfl⟩
    exact ⟨fun eq y hy => eq ▸ upper y hy,fun best => (upper u hu).antisymm (h ▸ best hw)⟩
  have minimum (x : X) : ∃ u, (x,u)∈G ∧ ∀ y, (x,y)∈G → u≤y := by
    let F := {u : ℝ | (x,u)∈G}
    have h : IsClosed F := closed.preimage (continuous_const.prodMk continuous_id)
    exact (isCompact_Icc.of_isClosed_subset h (fun _ hu => hu.1)).exists_isMinOn
      (ex x) continuous_id.continuousOn
  choose θ hθ least using minimum
  have ls : LowerSemicontinuous θ := by
    apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro a
    have cp := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).inter_right (isClosed_Iic (a:=a))
    let H := G ∩ Prod.snd ⁻¹' Iic a
    have cl := closed_feasible H (closed.inter (isClosed_Iic.preimage continuous_snd)) (by
      intro x; exact ⟨_,cp,Filter.Eventually.of_forall (fun _ _ h => ⟨h.1.1,h.2⟩)⟩)
    convert cl using 1
    ext x; exact ⟨fun h => ⟨θ x,hθ x,h⟩,fun ⟨u,hu,h⟩ => (least x u hu).trans h⟩
  exact ⟨θ,ls,ls.measurable,fun x => ⟨(hθ x).1,(opts _ _ (hθ x).1).mp (hθ x).2,
    fun u hu h => least x u ⟨hu,(opts _ _ hu).mpr h⟩⟩⟩

/-- The original restricted-maximum test for the least optimizer. -/
theorem least_maximizer_test (f : ℝ → ℝ) (cf : Continuous f) {θ t : ℝ}
    (ht : t∈Icc 0 1) (hθ : θ∈Icc 0 1) (best : IsMaxOn f (Icc 0 1) θ)
    (least : ∀ u∈Icc 0 1, IsMaxOn f (Icc 0 1) u → θ≤u) :
    θ≤t ↔ sSup (f '' Icc 0 t)=sSup (f '' Icc 0 1) := by
  have top : IsGreatest (f '' Icc 0 1) (f θ) :=
    ⟨mem_image_of_mem f hθ,fun _ ⟨_,hu,h⟩ => h ▸ best hu⟩
  obtain ⟨u,hu,eq,high⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr ht.1) cf.continuousOn
  rw [top.csSup_eq,eq]
  constructor
  · intro h; exact le_antisymm (best ⟨hu.1,hu.2.trans ht.2⟩) (high _ ⟨hθ.1,h⟩)
  · intro same
    have full : IsMaxOn f (Icc 0 1) u := by
      intro y hy; change f y≤f u; rw [same]; exact best hy
    exact (least u ⟨hu.1,hu.2.trans ht.2⟩ full).trans hu.2
end Paper.Reporting
