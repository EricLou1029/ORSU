import Paper.LocalGraphRealization
import Paper.Ellipsoid
import Paper.FiberCertificate

/-! Fixed-experiment geometry, effective observations and the linear coefficient in §11. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric PaperGeometry LocalGraph VectorRisk
open scoped RealInnerProductSpace Pointwise
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- State geometry in nominal head/tail coordinates. The spectral model supplies
these properties through the local graph lemma. -/
structure Geometry (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  H : E →L[ℝ] E
  L : F →L[ℝ] F
  M : ℝ
  gap : ℝ
  amplitude_pos : 0<M
  gap_pos : 0<gap
  separation : ∀ X, gap*‖X‖≤‖residual H L X‖
  K : ℝ → Set (HilbertPair E F)
  compact : ∀ δ, IsCompact (K δ)
  amplitude : ∀ δ x, x∈K δ → ‖x‖≤M
  graph : ∀ δ, 0<δ → 2*δ<gap → ∀ u z, ‖WithLp.toLp 2 (u,δ • z)‖≤M →
    (z∈directions H L u → WithLp.toLp 2 (u,δ • z)∈K δ) ∧
    (WithLp.toLp 2 (u,δ • z)∈K δ → z∈factor δ gap • directions H L u)

variable (c : Geometry E F)

def operatorBall := {X : E →L[ℝ] F | ‖residual c.H c.L X‖≤1}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem operator_norm {X : E →L[ℝ] F} (hX : X∈operatorBall c) : ‖X‖≤1/c.gap := by
  apply (le_div_iff₀ c.gap_pos).mpr
  rw [mul_comm]; exact (c.separation X).trans hX

theorem operator_compact : IsCompact (operatorBall c) := by
  apply (isCompact_closedBall (0:E →L[ℝ] F) (1/c.gap)).of_isClosed_subset
  · apply isClosed_le _ continuous_const
    apply Continuous.norm
    exact (continuous_id.clm_comp_const c.H).sub (continuous_id.const_clm_comp c.L)
  · intro X hX; simpa using operator_norm c hX

def tailSet := {z : F | ∃ u : E, ‖u‖≤c.M ∧ z∈directions c.H c.L u}

theorem tail_compact : IsCompact (tailSet c) := by
  have h := ((operator_compact c).prod (isCompact_closedBall (0:E) c.M)).image
    (show Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) from continuous_fst.clm_apply continuous_snd)
  convert h using 1
  ext z; constructor
  · rintro ⟨u,hu,X,hX,rfl⟩; exact ⟨(X,u),⟨hX,by simpa using hu⟩,rfl⟩
  · rintro ⟨⟨X,u⟩,⟨hX,hu⟩,rfl⟩; exact ⟨u,by simpa using hu,X,hX,rfl⟩

theorem tail_norm {z : F} (hz : z∈tailSet c) : ‖z‖≤c.M/c.gap := by
  obtain ⟨u,hu,X,hX,rfl⟩ := hz
  exact (X.le_opNorm _).trans ((mul_le_mul (operator_norm c hX) hu (norm_nonneg _) (by positivity [c.gap_pos])).trans_eq (by ring))

def effectiveBody (ν : ℝ) : Set (HilbertPair F N) := {w | w.fst∈tailSet c ∧ ‖w.snd‖≤ν}

theorem effective_compact (ν : ℝ) : IsCompact (effectiveBody (N:=N) c ν) := by
  have h := ((tail_compact c).prod (isCompact_closedBall (0:N) ν)).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ F N).symm.continuous
  convert h using 1
  ext z; constructor
  · rintro ⟨hs,hn⟩; exact ⟨(z.fst,z.snd),⟨hs,by simpa using hn⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,⟨hs,hn⟩,rfl⟩; exact ⟨hs,by simpa using hn⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem zero_direction (u : E) : (0:F)∈directions c.H c.L u :=
  ⟨0,by simp [LocalGraph.residual],by simp⟩

omit [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] in
theorem effective_zero {ν : ℝ} (hν : 0≤ν) : (0:HilbertPair F N)∈effectiveBody c ν :=
  ⟨⟨0,by simpa using c.amplitude_pos.le,zero_direction c 0⟩,by simpa using hν⟩

def includeHead : E →L[ℝ] HilbertPair E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E F)

def includeTail : F →L[ℝ] HilbertPair E F :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E F)

def headMap (O : HilbertPair E F →L[ℝ] N) := O.comp includeHead
def tailMap (O : HilbertPair E F →L[ℝ] N) := O.comp includeTail

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] in
theorem split_apply (O : HilbertPair E F →L[ℝ] N) (u : E) (z : F) :
    O (WithLp.toLp 2 (u,z))=headMap O u+tailMap O z := by
  change _=O (includeHead u)+O (includeTail z)
  rw [←map_add]; apply congrArg O; apply WithLp.ofLp_injective 2
  exact Prod.ext (add_zero _).symm (zero_add _).symm

def projector (O : HilbertPair E F →L[ℝ] N) := (headMap O).toLinearMap.range.starProjection
def complement (O : HilbertPair E F →L[ℝ] N) := ContinuousLinearMap.id ℝ N-projector O
def nominal (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G) :=
  (headMap T).comp (Ellipsoid.pinv (headMap O))
def disturbance (O : HilbertPair E F →L[ℝ] N) : HilbertPair F N →L[ℝ] N :=
  (tailMap O).comp (WithLp.fstL 2 ℝ F N)+WithLp.sndL 2 ℝ F N
def projected (O : HilbertPair E F →L[ℝ] N) := (complement O).comp (disturbance O)
def centered (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G) :=
  (tailMap T).comp (WithLp.fstL 2 ℝ F N)-(nominal O T).comp (disturbance O)

def linearCoefficient (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G) (ν : ℝ) :=
  linearRisk (effectiveBody c ν) (projected O) (centered O T) 0

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] [FiniteDimensional ℝ G] in
theorem nominal_exact (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)
    (hdet : (headMap O).toLinearMap.ker ≤ (headMap T).toLinearMap.ker) (u : E) :
    nominal O T (headMap O u)=headMap T u := by
  have h := hdet ((headMap O).toLinearMap.ker.starProjection_apply_mem u)
  rw [←Ellipsoid.residual_eq_kernel_projection] at h
  change headMap T (u-Ellipsoid.pinv (headMap O) (headMap O u))=0 at h
  rw [map_sub,sub_eq_zero] at h; exact h.symm

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] in
theorem complement_head (O : HilbertPair E F →L[ℝ] N) (u : E) : complement O (headMap O u)=0 := by
  change headMap O u-projector O (headMap O u)=0; apply sub_eq_zero.mpr
  exact (Submodule.starProjection_eq_self_iff.mpr (show headMap O u ∈ (headMap O).toLinearMap.range from ⟨u,rfl⟩)).symm

theorem coefficient_attained (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)
    {ν : ℝ} (hν : 0≤ν) : ∃ J : N →L[ℝ] G, 0≤linearCoefficient c O T ν ∧
    ∀ w∈effectiveBody c ν, ‖centered O T w-J (projected O w)‖≤linearCoefficient c O T ν := by
  obtain ⟨J,hJ⟩ := linearRisk_attained (O:=projected O) (T:=centered O T)
    (effective_compact c ν) ⟨0,effective_zero c hν⟩ le_rfl
  exact ⟨J,hJ.1,fun w hw => by simpa only [add_zero,norm_sub_rev (J _) _,linearCoefficient] using hJ.2 w hw 0 (by simp)⟩

end Paper.FixedExperiment
