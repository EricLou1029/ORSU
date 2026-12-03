import Paper.TraceStates
import Paper.ReportingSpectrum
import Paper.OptimalMultiplierSelection

/-! Section 2. The compact set of admissible covariance, projector and state triples. -/
noncomputable section
namespace Paper.TraceCutoff
open Set ScalarPrice
open scoped RealInnerProductSpace
abbrev PositiveCovariance (n : ℕ) := {C : Endom n // C.IsPositive}
abbrev Triple (n : ℕ) := PositiveCovariance n × Endom n × Space n

def witnessTriples {n : ℕ} (A : Endom n) (k : Fin n) (δ M : ℝ) : Set (Triple n) :=
  {z | ‖z.1.val-A‖≤δ ∧ IsStarProjection z.2.1 ∧ Module.finrank ℝ z.2.1.range=k.val+1 ∧
    z.2.1 z.2.2=z.2.2 ∧ ‖z.2.2‖≤M ∧
    LinearMap.trace ℝ (Space n) (z.2.1.comp z.1.val).toLinearMap=
      ∑ i∈Finset.Iic k,Target.eigenvalue z.1.val z.1.property.isSymmetric i}

private theorem continuous_trace {n : ℕ} : Continuous (fun P : Endom n => LinearMap.trace ℝ (Space n) P.toLinearMap) := by
  simp_rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply continuous_finsetSum; intro i _
  change Continuous (fun P : Endom n => ⟪EuclideanSpace.basisFun (Fin n) ℝ i,P (EuclideanSpace.basisFun (Fin n) ℝ i)⟫)
  fun_prop

private theorem star_trace {n : ℕ} (P : Endom n) (hp : IsStarProjection P) :
    LinearMap.trace ℝ (Space n) P.toLinearMap=(Module.finrank ℝ P.range:ℝ) := by
  have same : P=P.range.starProjection := (isStarProjection_iff_eq_starProjection_range.mp hp).choose_spec
  simpa only [←same] using trace_projection P.range

theorem compact_witnessTriples {n : ℕ} (A : Endom n) (k : Fin n) (δ M : ℝ) :
    IsCompact (witnessTriples A k δ M) := by
  let tr (P : Endom n) := LinearMap.trace ℝ (Space n) P.toLinearMap
  let box := (Subtype.val ⁻¹' Metric.closedBall A δ : Set (PositiveCovariance n)) ×ˢ
    (Metric.closedBall 0 1 : Set (Endom n)) ×ˢ (Metric.closedBall 0 M : Set (Space n))
  let graph := {z : Triple n | z.2.1.comp z.2.1=z.2.1 ∧ z.2.1.adjoint=z.2.1 ∧
    tr z.2.1=(k.val+1:ℕ) ∧ z.2.1 z.2.2=z.2.2 ∧ tr (z.2.1.comp z.1.val)=
      ∑ i∈Finset.Iic k,Target.eigenvalue z.1.val z.1.property.isSymmetric i}
  have cp : IsCompact box := (Reporting.positive_operator_closed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall A δ)).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have fac : Continuous (fun z : Triple n => z.1.val) := continuous_subtype_val.comp continuous_fst
  have left : Continuous (fun z : Triple n => z.2.1) := continuous_fst.comp continuous_snd
  have right : Continuous (fun z : Triple n => z.2.2) := continuous_snd.comp continuous_snd
  have e : Continuous (fun z : Triple n => ∑ i∈Finset.Iic k,Target.eigenvalue z.1.val z.1.property.isSymmetric i) :=
    continuous_finsetSum _ (fun i _ => Reporting.continuous_eigenvalue _ fac _ i)
  have closed : IsClosed graph := by
    simp only [graph,ofPred_and]
    refine (isClosed_eq (Reporting.continuous_compose.comp (left.prodMk left)) left).inter ?_
    refine (isClosed_eq (ContinuousLinearMap.adjoint.continuous.comp left) left).inter ?_
    refine (isClosed_eq (continuous_trace.comp left) continuous_const).inter ?_
    exact (isClosed_eq (by fun_prop) right).inter (isClosed_eq
      (continuous_trace.comp (Reporting.continuous_compose.comp (left.prodMk fac))) e)
  have same : witnessTriples A k δ M=box∩graph := by
    ext z
    constructor
    · rintro ⟨dist,hp,dim,fixed,hm,eq⟩
      have s : z.2.1=z.2.1.range.starProjection := (isStarProjection_iff_eq_starProjection_range.mp hp).choose_spec
      have normP : ‖z.2.1‖≤1 := by
        apply z.2.1.opNorm_le_bound zero_le_one; intro x
        simpa only [one_mul,←s] using z.2.1.range.norm_starProjection_apply_le x
      obtain ⟨idem,adj⟩ := isStarProjection_iff'.mp hp
      exact ⟨⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using dist,
        by simpa [Metric.mem_closedBall] using normP,by simpa [Metric.mem_closedBall] using hm⟩,
        idem,adj,(star_trace _ hp).trans (by exact_mod_cast dim),fixed,eq⟩
    · rintro ⟨⟨hc,_,hm⟩,idem,adj,dim,fixed,eq⟩
      have hp : IsStarProjection z.2.1 := isStarProjection_iff'.mpr ⟨idem,adj⟩
      have d : (Module.finrank ℝ z.2.1.range:ℝ)=(k.val+1:ℕ) := (star_trace _ hp).symm.trans dim
      exact ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hc,hp,by exact_mod_cast d,
        fixed,by simpa [Metric.mem_closedBall] using hm,eq⟩
  exact same ▸ cp.inter_right closed

theorem state_image_witnessTriples {n : ℕ} (A : Endom n) (k : Fin n) (δ M : ℝ) :
    (fun z : Triple n => z.2.2) '' witnessTriples A k δ M=covarianceClass A k δ M := by
  ext x; rw [covarianceClass_projector_iff]; constructor
  · rintro ⟨⟨C,P,x⟩,⟨d,hp,dim,fixed,hm,eq⟩,rfl⟩
    exact ⟨hm,C.val,C.property,d,P,hp,dim,fixed,eq⟩
  · rintro ⟨hm,C,hC,d,P,hp,dim,fixed,eq⟩
    exact ⟨⟨⟨C,hC⟩,P,x⟩,⟨d,hp,dim,fixed,hm,eq⟩,rfl⟩
end Paper.TraceCutoff
