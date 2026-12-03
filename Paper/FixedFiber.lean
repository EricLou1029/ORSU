import Paper.FixedExperiment

/-! Limiting target fibers, their common-datum certificates and their largest radius. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric Filter PaperGeometry LocalGraph VectorRisk
open scoped RealInnerProductSpace Pointwise Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
variable (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)

abbrev Witness (E F N : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E × (E →L[ℝ] F) × N

def budget (ν : ℝ) : Set (Witness E F N) :=
  closedBall 0 c.M ×ˢ (operatorBall c ×ˢ closedBall 0 ν)

def evaluate (p : Witness E F N) : HilbertPair F N := WithLp.toLp 2 (p.2.1 p.1,p.2.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] in
theorem continuous_evaluate : Continuous (evaluate (E:=E) (F:=F) (N:=N)) := by
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ F N).symm.continuous.comp
    ((continuous_snd.fst.clm_apply continuous_fst).prodMk continuous_snd.snd)

def coordinates (p : Witness E F N) := ((headMap O p.1,projected O (evaluate p)),centered O T (evaluate p))

def limitingRelation (ν : ℝ) : Set ((N × N) × G) := coordinates O T '' budget c ν

omit [FiniteDimensional ℝ G] in
theorem relation_compact (ν : ℝ) : IsCompact (limitingRelation c O T ν) :=
  ((isCompact_closedBall (0:E) c.M).prod ((operator_compact c).prod (isCompact_closedBall (0:N) ν))).image
    (((((headMap O).continuous.comp continuous_fst).prodMk ((projected O).continuous.comp continuous_evaluate))).prodMk
      ((centered O T).continuous.comp continuous_evaluate))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] [FiniteDimensional ℝ G] in
theorem relation_nonempty {ν : ℝ} (hν : 0≤ν) : (limitingRelation c O T ν).Nonempty :=
  ⟨_,mem_image_of_mem _ (show (0:Witness E F N) ∈ budget c ν from
    ⟨by simpa using c.amplitude_pos.le,by simp [operatorBall,LocalGraph.residual],by simpa using hν⟩)⟩

def width {V : Type*} (R : Set (V × G)) :=
  sSup ((fun y => fiberRadius {z : G | (y,z)∈R}) '' {y | ∃ z,(y,z)∈R})

theorem width_certificate {V : Type*} [TopologicalSpace V] [T2Space V]
    {R : Set (V × G)} (hc : IsCompact R) (hn : R.Nonempty) :
    ∃ y : V, ∃ u : Fin (Module.finrank ℝ G+1) → G,
      (∀ i,(y,u i)∈R) ∧ fiberRadius (range u)=width R ∧
      ∀ y' : V, (∃ z,(y',z)∈R) → fiberRadius {z : G | (y',z)∈R}≤width R := by
  obtain ⟨y,u,hu,he,hm⟩ := largest_fiber_certificate hc hn
  let val := fiberRadius (range u)
  have mx : IsGreatest ((fun y => fiberRadius {z : G | (y,z)∈R}) '' {y | ∃ z,(y,z)∈R}) val :=
    ⟨⟨y,⟨_,hu 0⟩,he.symm⟩,by rintro r ⟨z,hz,eq⟩; rw [←eq]; exact hm z hz⟩
  have eq : width R=val := mx.csSup_eq
  exact ⟨y,u,hu,eq.symm,fun y' h => (hm y' h).trans_eq eq.symm⟩

def unrestrictedCoefficient (ν : ℝ) := width (limitingRelation c O T ν)

theorem limiting_certificate {ν : ℝ} (hν : 0≤ν) :
    ∃ uv : N × N, ∃ p : Fin (Module.finrank ℝ G+1) → Witness E F N,
      (∀ i, p i∈budget c ν ∧ (coordinates O T (p i)).1=uv) ∧
      fiberRadius (range (fun i => centered O T (evaluate (p i))))=unrestrictedCoefficient c O T ν ∧
      ∀ uv' : N × N, (∃ z,(uv',z)∈limitingRelation c O T ν) →
        fiberRadius {z | (uv',z)∈limitingRelation c O T ν}≤unrestrictedCoefficient c O T ν := by
  obtain ⟨uv,y,hy,he,hm⟩ := width_certificate (relation_compact c O T ν) (relation_nonempty c O T hν)
  choose p hp eq using hy
  have point (i) : centered O T (evaluate (p i))=y i := congrArg Prod.snd (eq i)
  refine ⟨uv,p,fun i => ⟨hp i,congrArg Prod.fst (eq i)⟩,?_,hm⟩
  rw [show (fun i => centered O T (evaluate (p i)))=y from funext point]; exact he

end Paper.FixedExperiment
