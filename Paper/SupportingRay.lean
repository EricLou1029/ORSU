import ScalarPrice.Linear
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Supporting contacts in the boundary reduction of Appendix E. -/
noncomputable section
namespace Paper.HyperplaneEnergy
open Set ScalarPrice
open scoped RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Moving a nonzero point radially out to a supported face of a symmetric compact
convex set. The common support value is strictly positive. -/
theorem supported_ray {C : Set E} (hc : IsCompact C) (hconv : Convex ℝ C)
    (hzero : (0:E) ∈ C) (hs : ∀ y ∈ C, -y ∈ C) (hball : ∀ y ∈ C, ‖y‖ ≤ 1)
    (hspan : Submodule.span ℝ C = ⊤) {v : E} (hv : v ∈ C) (hn : v ≠ 0) :
    ∃ t ≥ (1:ℝ), t • v ∈ C ∧ ∃ l : E, ‖l‖ = 1 ∧ 0 < ⟪l,t • v⟫ ∧
      ∀ z ∈ C, ⟪l,z⟫ ≤ ⟪l,t • v⟫ := by
  let D := Ici (1:ℝ) ∩ (fun r : ℝ => r • v) ⁻¹' C
  have hne : D.Nonempty := ⟨1,by simp,by simpa using hv⟩
  have hct : Continuous (fun r : ℝ => r • v) := continuous_id.smul continuous_const
  have hd : IsClosed D := isClosed_Ici.inter (hc.isClosed.preimage hct)
  have bdd : BddAbove D := by
    refine ⟨1 / ‖v‖,fun r hr => (le_div_iff₀ (norm_pos_iff.mpr hn)).mpr ?_⟩
    have hr1 : (1 : ℝ) ≤ r := hr.1
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_trans zero_le_one hr1)]
      using hball _ hr.2
  let t := sSup D
  have ht : t ∈ D := hd.csSup_mem hne bdd
  have hbdy : t • v ∉ interior C := by
    intro h
    have ho : IsOpen ((fun r : ℝ => r • v) ⁻¹' interior C) := isOpen_interior.preimage hct
    obtain ⟨ε,hε,hin⟩ := Metric.isOpen_iff.mp ho t h
    have hball' : t+ε/2 ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
    have hlow : 1 ≤ t := ht.1
    have hpoint : (t+ε/2) • v ∈ interior C := hin hball'
    have hmem : t+ε/2 ∈ D := ⟨by change 1 ≤ t+ε/2; linarith,
      (show (t+ε/2) • v ∈ C from interior_subset hpoint)⟩
    have hle : t+ε/2 ≤ t := le_csSup bdd hmem
    linarith
  have hinter : (interior C).Nonempty := by
    apply hconv.interior_nonempty_iff_affineSpan_eq_top.mpr
    apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E ⟨0,hzero⟩).mpr
    simpa [vectorSpan_eq_span_vsub_set_right ℝ hzero] using hspan
  obtain ⟨f,s,hf,hupper,hlo⟩ := geometric_hahn_banach_of_nonempty_interior hconv
    (convex_singleton (t • v)) (disjoint_singleton_right.mpr hbdy) hinter (singleton_nonempty _)
  have hub (z) (hz : z ∈ C) : f z ≤ f (t • v) := (hupper z hz).trans (hlo _ rfl)
  have hpos : 0 < f (t • v) := by
    by_contra! hneg
    have sub : Submodule.span ℝ C ≤ LinearMap.ker f.toLinearMap := by
      apply Submodule.span_le.mpr
      intro z hz
      have h := (hub (-z) (hs z hz)).trans hneg
      change f z = 0
      exact ((hub z hz).trans hneg).antisymm (by simpa using h)
    rw [hspan,top_le_iff] at sub
    exact hf (ContinuousLinearMap.ext (fun z => LinearMap.congr_fun (LinearMap.ker_eq_top.mp sub) z))
  let a := (InnerProductSpace.toDual ℝ E).symm f
  have ha (z : E) : ⟪a,z⟫ = f z := InnerProductSpace.toDual_symm_apply
  have han : 0 < ‖a‖ := by
    apply norm_pos_iff.mpr
    intro h
    have h' := ha (t • v)
    rw [h,inner_zero_left] at h'
    linarith
  refine ⟨t,ht.1,ht.2,‖a‖⁻¹ • a,?_,?_,?_⟩
  · simp [norm_smul,han.ne']
  · rw [real_inner_smul_left,ha]; exact mul_pos (inv_pos.mpr han) hpos
  · intro z hz
    simp only [real_inner_smul_left,ha]
    exact mul_le_mul_of_nonneg_left (hub z hz) (inv_nonneg.mpr han.le)

end Paper.HyperplaneEnergy
