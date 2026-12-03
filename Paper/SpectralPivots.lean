import Paper.ReportingSpectrum
import Paper.ReportingDecoder

/-! Projecting the standard coordinate vectors gives a spanning, ordered list
of eigenvectors in which zero entries and multiplicities are permitted. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Set Target Submodule Ellipsoid
open scoped RealInnerProductSpace
variable {n : ℕ}

def eigProjector (A : Endom n) (ev : ℝ) : Endom n :=
  let D := A-ev • ContinuousLinearMap.id ℝ (Space n)
  ContinuousLinearMap.id ℝ (Space n)-(pinv D).comp D

theorem eigProjector_eigen (A : Endom n) (ev : ℝ) (u : Space n) :
    A (eigProjector A ev u)=ev • eigProjector A ev u := by
  let D := A-ev • ContinuousLinearMap.id ℝ (Space n)
  have eq : eigProjector A ev u=D.toLinearMap.ker.starProjection u := residual_eq_kernel_projection D u
  have h := (D.toLinearMap.ker.orthogonalProjectionOnto u).property
  change D (D.toLinearMap.ker.starProjection u)=0 at h
  rw [←eq] at h
  exact sub_eq_zero.mp h

theorem eigProjector_fixes (A : Endom n) (ev : ℝ) {u : Space n} (hu : A u=ev • u) :
    eigProjector A ev u=u := by
  simp [eigProjector,ContinuousLinearMap.comp_apply,hu]

def pivot (A : Endom n) (a : Fin n → ℝ) (j : Fin (n*n)) : Space n :=
  eigProjector A (a j.divNat) ((EuclideanSpace.basisFun (Fin n) ℝ) j.modNat)

theorem pivot_span (A : Endom n) (sym : A.IsSymmetric) :
    span ℝ (range (pivot A (eigenvalue A sym)))=⊤ := by
  let b := sym.eigenvectorBasis finrank_euclideanSpace_fin
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let a := eigenvalue A sym
  let V := span ℝ (range (pivot A a))
  have mem (i j : Fin n) : eigProjector A (a i) (e j)∈V := by
    have eq := finProdFinEquiv.symm_apply_apply (i,j)
    have left := congrArg Prod.fst eq
    have right := congrArg Prod.snd eq
    apply Submodule.subset_span
    exact ⟨finProdFinEquiv (i,j),by simp only [pivot,show (finProdFinEquiv (i,j)).divNat=i from left,
      show (finProdFinEquiv (i,j)).modNat=j from right]; rfl⟩
  have inc (i : Fin n) : b i∈V := by
    have h := eigProjector_fixes A (a i) ((canonical_frame A sym).2.2 i)
    change eigProjector A (a i) (b i)=b i at h
    rw [←h,←e.sum_repr (b i),map_sum]
    apply Submodule.sum_mem; intro j _; rw [map_smul]; exact V.smul_mem _ (mem _ _)
  apply eq_top_iff.mpr
  intro x _
  rw [←b.sum_repr x]
  exact V.sum_mem (fun i _ => V.smul_mem _ (inc i))

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
attribute [local instance] opMeasurable opBorel


omit [TopologicalSpace X] [BorelSpace X] in
theorem measurable_eigProjector (W : X → Endom n) (c : X → ℝ) (mw : Measurable W) (mc : Measurable c) :
    Measurable fun x => eigProjector (W x) (c x) := by
  have md := mw.sub (mc.smul (measurable_const (a:=ContinuousLinearMap.id ℝ (Space n))))
  exact measurable_const.sub (measurable_compose (measurable_pinv.comp md) md)

theorem measurable_pivot (W : X → Endom n) (cw : Continuous W) (hw : ∀ x, (W x).IsSymmetric)
    (j : Fin (n*n)) : Measurable fun x => pivot (W x) (eigenvalue (W x) (hw x)) j := by
  have h := measurable_eigProjector W _ cw.measurable ((continuous_eigenvalue W cw hw j.divNat).measurable)
  exact (ContinuousLinearMap.apply ℝ (Space n) ((EuclideanSpace.basisFun (Fin n) ℝ) j.modNat)).continuous.measurable.comp h
end Paper.Reporting
