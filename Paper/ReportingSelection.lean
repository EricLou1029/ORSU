import Paper.Reporting
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Measurable extrema and optimal scalar multipliers with varying data and model parameters. -/
noncomputable section
namespace Paper.Reporting
open Set Filter
open scoped Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem compact_projection (G : Set (X×Y)) (hg : IsClosed G) (C : Set Y) (hc : IsCompact C) :
    IsClosed {x : X | ∃ y∈C, (x,y)∈G} := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let S : Set (X×C) := (fun p : X×C => (p.1,p.2.val)) ⁻¹' G
  have closed : IsClosed S := hg.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace S closed using 1
  ext x; constructor
  · rintro ⟨y,hy,h⟩; exact ⟨(x,⟨y,hy⟩),h,rfl⟩
  · rintro ⟨⟨x,y⟩,h,rfl⟩; exact ⟨y,y.property,h⟩

/-- A single-valued closed graph with a proper metric target defines a Borel
map even when its values are unbounded near singular parameters. -/
theorem measurable_closed_graph {Z : Type*} [MetricSpace Z] [ProperSpace Z] [Nonempty Z]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace X] [BorelSpace X]
    (f : X → Z) (graph : IsClosed {p : X×Z | f p.1=p.2}) : Measurable f := by
  classical
  let z₀ : Z := Classical.arbitrary Z
  apply measurable_of_isClosed
  intro C hc
  let Cn (n : ℕ) := C ∩ Metric.closedBall z₀ n
  have cp (n) : IsCompact (Cn n) := (isCompact_closedBall z₀ (n:ℝ)).inter_left hc
  have eq : f ⁻¹' C=⋃ n : ℕ, {x | ∃ z∈Cn n, f x=z} := by
    ext x; rw [mem_iUnion]; constructor
    · intro h; obtain ⟨n,hn⟩ := exists_nat_ge (dist (f x) z₀)
      exact ⟨n,f x,⟨h,hn⟩,rfl⟩
    · rintro ⟨n,z,h,rfl⟩; exact h.1
  rw [eq]
  exact MeasurableSet.iUnion (fun n => (compact_projection _ graph (Cn n) (cp n)).measurableSet)

/-- Local uniform bounds by compact sets suffice to project a closed graph. -/
theorem closed_feasible (G : Set (X×Y)) (hg : IsClosed G)
    (bounds : ∀ x : X, ∃ C : Set Y, IsCompact C ∧ ∀ᶠ x' in 𝓝 x, ∀ y, (x',y)∈G → y∈C) :
    IsClosed {x : X | ∃ y, (x,y)∈G} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨C,hC,near⟩ := bounds x
  have absent : x ∈ {x : X | ∃ y∈C, (x,y)∈G}ᶜ := fun ⟨y,_,h⟩ => hx ⟨y,h⟩
  filter_upwards [near,(compact_projection G hg C hC).isOpen_compl.mem_nhds absent] with x' hnear hout
  exact fun ⟨y,h⟩ => hout ⟨y,hnear y h,h⟩

/-- A maximum on each nonempty fiber is upper semicontinuous, including at
ties between different maximizers. -/
theorem maximum_usc (G : Set (X×Y)) (hg : IsClosed G) (score : X×Y → ℝ) (hs : Continuous score)
    (bounds : ∀ x : X, ∃ C : Set Y, IsCompact C ∧ ∀ᶠ x' in 𝓝 x, ∀ y, (x',y)∈G → y∈C)
    (v : X → ℝ) (attain : ∀ x, IsGreatest (score '' ({x} ×ˢ univ ∩ G)) (v x)) :
    UpperSemicontinuous v := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  let S := G ∩ score ⁻¹' Ici a
  have c : IsClosed {x : X | ∃ y, (x,y)∈S} := closed_feasible S (hg.inter (isClosed_Ici.preimage hs)) (by
    intro x; obtain ⟨C,hC,near⟩ := bounds x
    refine ⟨C,hC,?_⟩
    filter_upwards [near] with z h y hy; exact h y hy.1)
  convert c using 1
  ext x; constructor
  · intro h
    obtain ⟨⟨z,y⟩,⟨hz,mem⟩,eq⟩ := (attain x).1
    have same : z=x := hz.1
    subst z; refine ⟨y,mem,?_⟩; change a≤score (x,y); rw [eq]; exact h
  · rintro ⟨y,mem,h⟩
    exact h.trans ((attain x).2 ⟨(x,y),⟨⟨rfl,mem_univ _⟩,mem⟩,rfl⟩)

/-- In particular the smallest first coordinate in a closed locally bounded
graph of optimal pairs is lower semicontinuous and Borel. -/
theorem smallest_multiplier [MeasurableSpace X] [BorelSpace X] (G : Set (X×(ℝ×ℝ)))
    (hg : IsClosed G) (bounds : ∀ x : X, ∃ C : Set (ℝ×ℝ), IsCompact C ∧
      ∀ᶠ x' in 𝓝 x, ∀ y, (x',y)∈G → y∈C)
    (a : X → ℝ) (attain : ∀ x, IsLeast ((fun p : X×(ℝ×ℝ) => p.2.1) '' ({x} ×ˢ univ ∩ G)) (a x)) :
    LowerSemicontinuous a ∧ Measurable a := by
  have neg := maximum_usc G hg (fun p => -p.2.1) (continuous_fst.comp continuous_snd).neg bounds
    (fun x => -a x) (by
      intro x; obtain ⟨⟨y,hy,eq⟩,lo⟩ := attain x
      refine ⟨⟨y,hy,congrArg Neg.neg eq⟩,?_⟩
      rintro _ ⟨p,hp,rfl⟩; exact neg_le_neg (lo ⟨p,hp,rfl⟩))
  have lower : LowerSemicontinuous a := by
    apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro z
    convert upperSemicontinuous_iff_isClosed_preimage.mp neg (-z) using 1
    ext x; change a x≤z ↔ -z ≤ -a x; exact neg_le_neg_iff.symm
  exact ⟨lower,lower.measurable⟩
end Paper.Reporting
