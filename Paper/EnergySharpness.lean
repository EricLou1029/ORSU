import Paper.Model
import Mathlib.Order.Filter.Tendsto

/-! The fixed pair of coordinate lines achieving the limiting energy one in
Appendix E. The infimum at each interior point of the segment is attained. -/
noncomputable section
namespace Paper.HyperplaneEnergy
open Set ScalarPrice Filter
open scoped Topology

def onAxis (x : Space 2) := x 0 = 0 ∨ x 1 = 0

def axisSegment (t : ℝ) : Space 2 :=
  (1-t) • EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1

def axisEnergies (v : Space 2) : Set ℝ :=
  {r | ∃ p q : Space 2, onAxis p ∧ onAxis q ∧ v=p+q ∧ r=‖p‖^2+‖q‖^2}

private theorem axisSegment_apply_zero (t : ℝ) : axisSegment t 0 = 1-t := by
  simp [axisSegment]

private theorem axisSegment_apply_one (t : ℝ) : axisSegment t 1 = t := by
  simp [axisSegment]

/-- The last assertion of Theorem 6.5 on a fixed family of two lines. -/
theorem fixed_axes_energy (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    axisSegment t ∈ convexHull ℝ {x : Space 2 | onAxis x ∧ ‖x‖≤1} ∧
    IsLeast (axisEnergies (axisSegment t)) ((1-t)^2+t^2) := by
  let e := fun i : Fin 2 => (EuclideanSpace.single i (1:ℝ) : Space 2)
  have h0 : (e 0) 1=0 := by simp [e]
  have h1 : (e 1) 0=0 := by simp [e]
  have hn (i : Fin 2) : ‖e i‖=1 := by simp [e]
  constructor
  · let S := {x : Space 2 | onAxis x ∧ ‖x‖≤1}
    have he0 : e 0 ∈ S := ⟨Or.inr h0,(hn 0).le⟩
    have he1 : e 1 ∈ S := ⟨Or.inl h1,(hn 1).le⟩
    exact (convex_convexHull ℝ S) (subset_convexHull ℝ S he0) (subset_convexHull ℝ S he1)
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  · constructor
    · refine ⟨(1-t) • e 0,t • e 1,Or.inr (by simp [h0]),Or.inl (by simp [h1]),rfl,?_⟩
      simp [norm_smul,hn,Real.norm_eq_abs]
    · rintro r ⟨x,y,hx,hy,he,rfl⟩
      have x0 := congrArg (fun z : Space 2 => z 0) he
      have x1 := congrArg (fun z : Space 2 => z 1) he
      change axisSegment t 0 = x 0 + y 0 at x0
      change axisSegment t 1 = x 1 + y 1 at x1
      rw [axisSegment_apply_zero] at x0
      rw [axisSegment_apply_one] at x1
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all <;> nlinarith [ht.1,ht.2]

theorem fixed_axes_energy_tendsto :
    Tendsto (fun t : ℝ => sInf (axisEnergies (axisSegment t))) (𝓝[>] 0) (𝓝 1) := by
  have cont : Continuous (fun t : ℝ => (1-t)^2+t^2) := by fun_prop
  have limit := (cont.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  apply Tendsto.congr' (f₁ := fun t : ℝ => (1-t)^2+t^2) _ (by simpa using limit)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
    with t ht ht'
  exact ((fixed_axes_energy t ⟨ht,ht'⟩).2.csInf_eq).symm

end Paper.HyperplaneEnergy
