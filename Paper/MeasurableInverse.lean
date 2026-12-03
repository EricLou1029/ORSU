import Paper.Ellipsoid
import Paper.ReportingSelection

/-! Borel dependence of the Moore–Penrose decoder on rectangular matrices,
including transitions between ranks (Appendix I). -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Set Ellipsoid
open scoped RealInnerProductSpace
variable {n m : ℕ}
private abbrev MatMap (n m : ℕ) := Space n →L[ℝ] Space m

private def penrose (A : MatMap n m) (L : MatMap m n) :=
  (∀ x, A (L (A x))=A x) ∧ (∀ y, L (A (L y))=L y) ∧
  (∀ y z, ⟪A (L y),z⟫=⟪y,A (L z)⟫) ∧ (∀ x t, ⟪L (A x),t⟫=⟪x,L (A t)⟫)

private theorem pinv_penrose (A : MatMap n m) : penrose A (pinv A) := by
  have left (x) : pinv A (A x)=A.toLinearMap.kerᗮ.starProjection x := by
    have h := residual_eq_kernel_projection A x
    rw [Submodule.starProjection_orthogonal_val,←h]; abel
  refine ⟨fun x => ?_,fun y => ?_,fun y z => ?_,fun x t => ?_⟩
  · rw [apply_pinv]; exact Submodule.starProjection_eq_self_iff.mpr ⟨x,rfl⟩
  · rw [left]; exact Submodule.starProjection_eq_self_iff.mpr (pinv_mem A y)
  · rw [apply_pinv,apply_pinv]; exact A.toLinearMap.range.inner_starProjection_left_eq_right _ _
  · rw [left,left]; exact A.toLinearMap.kerᗮ.inner_starProjection_left_eq_right _ _

private theorem penrose_iff (A : MatMap n m) (L : MatMap m n) : penrose A L ↔ pinv A=L := by
  constructor
  · rintro ⟨axa,lal,sa,sl⟩
    ext y : 1
    have proj : A (L y)=A.toLinearMap.range.starProjection y := by
      apply Eq.symm
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show A (L y) ∈ A.toLinearMap.range from ⟨_,rfl⟩)
      rintro _ ⟨x,rfl⟩
      change ⟪y-A (L y),A x⟫=0
      rw [inner_sub_left,sa,axa,sub_self]
    have lk : L y∈A.toLinearMap.kerᗮ := by
      apply (A.toLinearMap.ker.mem_orthogonal _).mpr
      intro x hx
      rw [←lal y,←sl]
      change A x=0 at hx; rw [hx,map_zero,inner_zero_left]
    have ker : pinv A y-L y∈A.toLinearMap.ker := by
      change A (pinv A y-L y)=0
      rw [map_sub,apply_pinv,proj,sub_self]
    have ort := A.toLinearMap.kerᗮ.sub_mem (pinv_mem A y) lk
    exact sub_eq_zero.mp ((inner_self_eq_zero.mp ((A.toLinearMap.ker.mem_orthogonal _).mp ort _ ker)))
  · rintro rfl; exact pinv_penrose A

theorem measurable_pinv [MeasurableSpace (MatMap n m)] [BorelSpace (MatMap n m)]
    [MeasurableSpace (MatMap m n)] [BorelSpace (MatMap m n)] :
    Measurable (pinv : MatMap n m → MatMap m n) := by
  apply measurable_closed_graph
  have eq : {p : MatMap n m × MatMap m n | pinv p.1=p.2}={p | penrose p.1 p.2} :=
    Set.ext (fun p => (penrose_iff p.1 p.2).symm)
  rw [eq]
  simp only [penrose,Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro _
  all_goals apply isClosed_eq <;> fun_prop
end Paper.Reporting
