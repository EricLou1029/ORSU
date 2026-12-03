import ScalarPrice.Linear
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
namespace Paper.HyperplaneEnergy
open Set ScalarPrice
open scoped RealInnerProductSpace Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unit balls in the hyperplanes with normals in N. -/
def slices (N : Set E) : Set E := {x | ‖x‖ ≤ 1 ∧ ∃ n ∈ N, ⟪x,n⟫ = 0}

theorem slices_compact {N : Set E} (hn : N.Finite) : IsCompact (slices N) := by
  have heq : slices N = ⋃ n ∈ N, Metric.closedBall 0 1 ∩ {z : E | ⟪z,n⟫ = 0} := by
    ext x
    simp only [slices,mem_ofPred_eq,mem_iUnion,mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
    aesop
  rw [heq]
  exact hn.isCompact_biUnion (fun n _ => (isCompact_closedBall _ _).inter_right
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const))

omit [FiniteDimensional ℝ E] in
theorem finite_slice_representation {N : Set E} {v : E} (hv : v ∈ convexHull ℝ (slices N)) :
    ∃ F : Set E, F.Finite ∧ F.Nonempty ∧ F ⊆ N ∧ v ∈ convexHull ℝ (slices F) := by
  classical
  obtain ⟨ι,_,x,a,hs,_,ha,h1,hx⟩ := eq_pos_convex_span_of_mem_convexHull hv
  have h (i : ι) : ∃ u ∈ N, ⟪x i,u⟫ = 0 := (hs (mem_range_self i)).2
  choose n hn ho using h
  have hi : Nonempty ι := by
    by_contra! he
    simp at h1
  refine ⟨range n,finite_range _,range_nonempty _,fun _ ⟨i,hi⟩ => hi ▸ hn i,?_⟩
  exact mem_convexHull_of_exists_fintype a x (fun i => (ha i).le) h1
    (fun i => ⟨(hs (mem_range_self i)).1,n i,mem_range_self i,ho i⟩) hx

omit [FiniteDimensional ℝ E] in
theorem norm_le_of_mem_slice_hull {N : Set E} {v : E} (hv : v ∈ convexHull ℝ (slices N)) :
    ‖v‖ ≤ 1 := by
  have sub : convexHull ℝ (slices N) ⊆ Metric.closedBall 0 1 :=
    convexHull_min (fun x hx => by simpa using hx.1) (convex_closedBall _ _)
  simpa using sub hv

omit [FiniteDimensional ℝ E] in
theorem slice_hull_symmetric {N : Set E} {v : E} (hv : v ∈ convexHull ℝ (slices N)) :
    -v ∈ convexHull ℝ (slices N) := by
  have eqn : -(slices N) = slices N := by
    ext x
    simp [slices]
  have h : -v ∈ -(convexHull ℝ (slices N)) := by simpa using hv
  rwa [← convexHull_neg,eqn] at h

omit [FiniteDimensional ℝ E] in
/-- If the finite family's hull does not span the ambient space, it is
contained in each of the family's hyperplanes. -/
theorem slice_hull_single_plane {N : Set E} {n : E} (hn : n ∈ N) (hu : ‖n‖=1)
    (hs : Submodule.span ℝ (convexHull ℝ (slices N)) ≠ ⊤) {v : E}
    (hv : v ∈ convexHull ℝ (slices N)) : ⟪v,n⟫=0 := by
  let f := (innerSL ℝ n).toLinearMap
  have surj : Function.Surjective f := by
    intro r
    refine ⟨r • n,?_⟩
    change ⟪n,r • n⟫=r
    simp [real_inner_smul_right,hu]
  have inc : f.ker ≤ Submodule.span ℝ (convexHull ℝ (slices N)) := by
    intro y hy
    by_cases hzero : y=0
    · simp [hzero]
    have pos := norm_pos_iff.mpr hzero
    have hinner : ⟪n,y⟫=0 := hy
    let z := ‖y‖⁻¹ • y
    have hz : z ∈ slices N := by
      refine ⟨?_,n,hn,?_⟩
      · simp [z,norm_smul,pos.ne']
      · rw [show ⟪z,n⟫ = ‖y‖⁻¹ * ⟪y,n⟫ from real_inner_smul_left ..,
          real_inner_comm n y,hinner,mul_zero]
    have h := (Submodule.span ℝ (convexHull ℝ (slices N))).smul_mem ‖y‖
      (Submodule.subset_span (subset_convexHull ℝ _ hz))
    simpa [z,smul_smul,pos.ne'] using h
  have eq := inc.eq_of_not_lt (fun hl => hs ((LinearMap.isCoatom_ker_of_surjective surj).2 _ hl))
  have mem : v ∈ Submodule.span ℝ (convexHull ℝ (slices N)) := Submodule.subset_span hv
  rw [← eq] at mem
  exact (real_inner_comm n v).trans (show ⟪n,v⟫ = 0 from mem)

end Paper.HyperplaneEnergy
