import Paper.FeatureFamily
import Mathlib.Analysis.InnerProductSpace.Trace

/-! Trace and spectral identities for the matrix moment relaxation in §10. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target Sylvester
open scoped RealInnerProductSpace
variable {n s : ℕ} {G F : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Pairing V ↦ tr(QV) on real moment operators. -/
def tracePair (Q : Endom n) : Endom n →ₗ[ℝ] ℝ where
  toFun V := LinearMap.trace ℝ (Space n) (Q.comp V).toLinearMap
  map_add' V Z := by simp [ContinuousLinearMap.comp_add]
  map_smul' t V := by simp

/-- The observation, target, and amplitude traces are all Gram pairings. -/
def gramTrace (T : Space n →L[ℝ] G) := tracePair (T.adjoint.comp T)

def traceVal : Endom n →ₗ[ℝ] ℝ := tracePair (ContinuousLinearMap.id ℝ _)

def squareMoment (J : Space n →L[ℝ] Space s) : Endom n →ₗ[ℝ] Fin s → ℝ :=
  LinearMap.pi fun i => let u := J.adjoint (EuclideanSpace.basisFun (Fin s) ℝ i)
    tracePair (InnerProductSpace.rankOne ℝ u u)

theorem tracePair_rankOne (Q : Endom n) (x : Space n) :
    tracePair Q (InnerProductSpace.rankOne ℝ x x) = ⟪x,Q x⟫ := by
  have eq : Q.comp (InnerProductSpace.rankOne ℝ x x) = InnerProductSpace.rankOne ℝ (Q x) x := by
    ext z
    simp [InnerProductSpace.rankOne_apply]
  change LinearMap.trace ℝ _ (Q.comp _).toLinearMap = _
  rw [eq,InnerProductSpace.trace_rankOne]

theorem gramTrace_rankOne (T : Space n →L[ℝ] G) (x : Space n) :
    gramTrace T (InnerProductSpace.rankOne ℝ x x) = ‖T x‖^2 := by
  rw [gramTrace,tracePair_rankOne]
  change ⟪x,T.adjoint (T x)⟫ = _
  rw [T.adjoint_inner_right,real_inner_self_eq_norm_sq]

theorem traceVal_rankOne (x : Space n) :
    traceVal (InnerProductSpace.rankOne ℝ x x) = ‖x‖^2 := by
  rw [traceVal,tracePair_rankOne]
  exact real_inner_self_eq_norm_sq x

theorem squareMoment_rankOne (J : Space n →L[ℝ] Space s) (x : Space n) (i : Fin s) :
    squareMoment J (InnerProductSpace.rankOne ℝ x x) i = ((J x) i)^2 := by
  let u := J.adjoint (EuclideanSpace.basisFun (Fin s) ℝ i)
  change tracePair (InnerProductSpace.rankOne ℝ u u) _ = _
  rw [tracePair_rankOne,InnerProductSpace.rankOne_apply,real_inner_smul_right]
  have hh : ⟪u,x⟫ = (J x) i := by
    rw [show ⟪u,x⟫ = ⟪EuclideanSpace.basisFun (Fin s) ℝ i,J x⟫ from J.adjoint_inner_left _ _]
    simp [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  have hh' : ⟪x,u⟫ = (J x) i := (real_inner_comm _ _).trans hh
  rw [hh,hh']
  ring

/-- The feature constraints are exactly the diagonal entries of J V J*. -/
theorem squareMoment_diagonal (J : Space n →L[ℝ] Space s) (V : Endom n) (i : Fin s) :
    squareMoment J V i = ⟪EuclideanSpace.basisFun (Fin s) ℝ i,
      (J.comp (V.comp J.adjoint)) (EuclideanSpace.basisFun (Fin s) ℝ i)⟫ := by
  let e := EuclideanSpace.basisFun (Fin s) ℝ i
  let u := J.adjoint e
  let Q := InnerProductSpace.rankOne ℝ u u
  change LinearMap.trace ℝ _ (Q.toLinearMap.comp V.toLinearMap) = ⟪e,J (V u)⟫
  rw [LinearMap.trace_comp_comm']
  change tracePair V Q = _
  rw [tracePair_rankOne]
  exact J.adjoint_inner_left _ _

theorem psd_decomposition (V : Endom n) (hp : V.IsPositive) :
    let b := hp.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
    let d := hp.isSymmetric.eigenvalues finrank_euclideanSpace_fin
    V = ∑ i, d i • InnerProductSpace.rankOne ℝ (b i) (b i) := by
  intro b d
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  change V (b i) = diagonal b d (b i)
  rw [diagonal_basis]
  exact hp.isSymmetric.apply_eigenvectorBasis _ i

theorem rankOne_test {f : Endom n →ₗ[ℝ] ℝ}
    (h : ∀ x : Space n, 0 ≤ f (InnerProductSpace.rankOne ℝ x x)) :
    ∀ V : Endom n, V.IsPositive → 0 ≤ f V := by
  intro V hp
  rw [psd_decomposition V hp,map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul]
  exact mul_nonneg (hp.toLinearMap.nonneg_eigenvalues _ i) (h _)

theorem gramTrace_nonneg (T : Space n →L[ℝ] G) {V : Endom n} (hV : V.IsPositive) :
    0 ≤ gramTrace T V := rankOne_test (fun x => by rw [gramTrace_rankOne]; positivity) V hV

theorem squareMoment_nonneg (J : Space n →L[ℝ] Space s) {V : Endom n} (hV : V.IsPositive) (i : Fin s) :
    0 ≤ squareMoment J V i := by
  let f := (LinearMap.proj i).comp (squareMoment J)
  apply rankOne_test (f := f) _ V hV
  intro x
  change 0 ≤ squareMoment J (InnerProductSpace.rankOne ℝ x x) i
  rw [squareMoment_rankOne]
  positivity

theorem norm_le_traceVal {V : Endom n} (hp : V.IsPositive) : ‖V‖ ≤ traceVal V := by
  let b := hp.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
  let d := hp.isSymmetric.eigenvalues finrank_euclideanSpace_fin
  have eq : V = diagonal b d := psd_decomposition V hp
  have tr : traceVal V = ∑ i, d i := by
    change LinearMap.trace ℝ _ V.toLinearMap = _
    exact hp.isSymmetric.trace_eq_sum_eigenvalues _
  have hd (i) : 0 ≤ d i := hp.toLinearMap.nonneg_eigenvalues _ i
  rw [tr,eq]
  apply norm_diagonal_le _ _ (Finset.sum_nonneg (fun i _ => hd i))
  intro i
  rw [abs_of_nonneg (hd i)]
  exact Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ _)

private theorem closed_all {X : Type*} [TopologicalSpace X] {I : Sort*} {p : X → I → Prop}
    (hp : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  simpa only [ofPred_forall] using isClosed_iInter hp

theorem psd_closed : IsClosed {V : Endom n | V.IsPositive} := by
  simp only [ContinuousLinearMap.isPositive_iff,LinearMap.IsSymmetric]
  apply IsClosed.inter
  · refine closed_all fun x => closed_all fun y => ?_
    change IsClosed {V : Endom n | ⟪V x,y⟫ = ⟪x,V y⟫}
    apply isClosed_eq <;> fun_prop
  · refine closed_all fun x => ?_
    change IsClosed {V : Endom n | 0 ≤ ⟪V x,x⟫}
    apply isClosed_le continuous_const
    fun_prop

theorem psd_convex : Convex ℝ {V : Endom n | V.IsPositive} := fun _ hV _ hU _ _ ha hb _ =>
  (hV.smul_of_nonneg ha).add (hU.smul_of_nonneg hb)

def primalSet (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (B : Set (Fin s → ℝ)) (M ε : ℝ) : Set (Endom n) :=
  {V | V.IsPositive ∧ traceVal V ≤ M^2 ∧ gramTrace O V ≤ ε^2 ∧ squareMoment J V ∈ B}

theorem primalSet_compact (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {B : Set (Fin s → ℝ)} (hc : IsClosed B) (M ε : ℝ) : IsCompact (primalSet J O B M ε) := by
  have closed : IsClosed (primalSet J O B M ε) :=
    psd_closed.inter ((isClosed_le traceVal.continuous_of_finiteDimensional continuous_const).inter
      ((isClosed_le (gramTrace O).continuous_of_finiteDimensional continuous_const).inter
        (hc.preimage (squareMoment J).continuous_of_finiteDimensional)))
  apply (isCompact_closedBall (0 : Endom n) (M^2)).of_isClosed_subset closed
  intro V hv
  simpa using (norm_le_traceVal hv.1).trans hv.2.1

/-- The form of the dual operator is the weighted sum of the original individual
quadratic costs, the observation energy and the feature coordinate squares. -/
theorem featureOperator_form (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (p : FeatureCoefficients s) (x : Space n) :
    ⟪x,featureOperator J O p x⟫ = p.1*‖x‖^2 + p.2.1*‖O x‖^2 + ∑ i, p.2.2 i*((J x) i)^2 := by
  change ⟪x,(p.1 • x + J.adjoint (diagonal (EuclideanSpace.basisFun (Fin s) ℝ) p.2.2 (J x))) +
    p.2.1 • O.adjoint (O x)⟫ = _
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    J.adjoint_inner_right,O.adjoint_inner_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have hw : ⟪J x,diagonal (EuclideanSpace.basisFun (Fin s) ℝ) p.2.2 (J x)⟫ =
        ∑ i, p.2.2 i*((J x) i)^2 := by
    simp only [Sylvester.diagonal,sum_apply,inner_sum,smul_apply,InnerProductSpace.rankOne_apply,real_inner_smul_right,
      EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right]
    apply Finset.sum_congr rfl
    intro i _
    simp [sq]
  rw [hw]; ring

end Paper.Moment

