import Paper.SpectralGramSchmidt
import Paper.SpectralPivots

/-! A deterministic Borel eigenframe, at repeated eigenvalues as well as
simple ones. The nonzero Gram–Schmidt residuals are read in coordinate order. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Target Set Submodule InnerProductSpace
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}

theorem measurable_ordered_frame (W : X → Endom n) (cw : Continuous W) (hw : ∀ x, (W x).IsSymmetric) :
    ∃ b : X → Fin n → Space n, (∀ i, Measurable fun x => b x i) ∧
      ∀ x, OrderedFrame (W x) (b x) (eigenvalue (W x) (hw x)) := by
  classical
  let a (x : X) := eigenvalue (W x) (hw x)
  let f (x : X) := pivot (W x) (a x)
  let g (x : X) := gramSchmidtNormed ℝ (f x)
  let J (x : X) := Finset.univ.filter (fun j : Fin (n*n) => g x j≠0)
  have mg (j) : Measurable fun x => g x j :=
    measurable_normalized_gramSchmidt f (measurable_pivot W cw hw) j
  have nz (x : X) (j : J x) : g x j.val≠0 := (Finset.mem_filter.mp j.property).2
  have orth (x : X) : Orthonormal ℝ (fun j : J x => g x j.val) := by
    let h (j : J x) : {i | gramSchmidtNormed ℝ (f x) i≠0} := ⟨j.val,nz x j⟩
    exact (gramSchmidtNormed_orthonormal' (𝕜:=ℝ) (f x)).comp h
      (fun i j e => Subtype.ext (congrArg (fun u : {i | gramSchmidtNormed ℝ (f x) i≠0} => u.val) e))
  have card (x : X) : (J x).card=n := by
    let V := span ℝ (range (fun j : J x => g x j.val))
    have whole : span ℝ (range (g x))=⊤ := by
      rw [show g x=gramSchmidtNormed ℝ (f x) from rfl,span_gramSchmidtNormed_range,span_gramSchmidt]
      exact pivot_span _ _
    have top : ⊤≤V := by
      rw [←whole]; apply span_le.mpr; rintro _ ⟨j,rfl⟩
      by_cases h : g x j=0
      · rw [h]; exact V.zero_mem
      · exact subset_span ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,rfl⟩
    have eq := Module.finrank_eq_card_basis (Module.Basis.mk (orth x).linearIndependent top)
    simpa [Space] using eq.symm
  let chooseIdx (S : Finset (Fin (n*n))) (i : Fin n) :=
    if h : S.card=n then S.orderEmbOfFin h i else finProdFinEquiv (i,i)
  let b (x : X) (i : Fin n) := g x (chooseIdx (J x) i)
  have good (S : Finset (Fin (n*n))) : MeasurableSet {x | J x=S} := by
    have eq : {x | J x=S} = ⋂ j : Fin (n*n), {x | (g x j≠0) ↔ j∈S} := by
      ext x; simp only [mem_ofPred_eq,mem_iInter]
      simp [J,Finset.ext_iff]
    rw [eq]; apply MeasurableSet.iInter; intro j
    have z : MeasurableSet {x | g x j=0} := (mg j) (measurableSet_singleton 0)
    by_cases h : j∈S
    · simp only [h,iff_true]; exact z.compl
    · simp only [h,iff_false,not_not]; exact z
  have mb (i : Fin n) : Measurable fun x => b x i := by
    intro C hc
    have eq : (fun x => b x i) ⁻¹' C = ⋃ S : Finset (Fin (n*n)),
        {x | J x=S} ∩ ((fun x => g x (chooseIdx S i)) ⁻¹' C) := by
      ext x; simp [b]
    rw [eq]; exact MeasurableSet.iUnion (fun S => (good S).inter (mg _ hc))
  refine ⟨b,mb,?_⟩
  intro x
  let e := (J x).orderIsoOfFin (card x)
  have bi (i : Fin n) : b x i=g x (e i).val := by simp [b,chooseIdx,card,e]
  have ev (i : Fin (n*n)) : W x (g x i)=a x i.divNat • g x i :=
    gramSchmidt_eigen _ (hw x) _ (f x)
      (fun j => eigProjector_eigen _ (a x j.divNat) _) i
  have fr : OrderedFrame (W x) (b x) (fun i => a x (e i).val.divNat) := by
    refine ⟨?_,?_,fun i => by rw [bi]; exact ev _⟩
    · rw [funext bi]; exact (orth x).comp e e.injective
    · intro i j h
      apply (canonical_frame _ (hw x)).2.1
      exact Nat.div_le_div_right (show (e i).val.val≤(e j).val.val from e.monotone h)
  have same : (fun i => a x (e i).val.divNat)=a x := by
    funext i
    have h := orderedFrame_weyl fr (canonical_frame _ (hw x)) i
    simpa only [sub_self,norm_zero,abs_nonpos_iff,sub_eq_zero] using h
  rwa [same] at fr
end Paper.Reporting
