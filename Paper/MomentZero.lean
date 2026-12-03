import Paper.MomentRecovery
import Paper.CompressedDecoder

/-! Reduced moment duality and the zero-noise decoder for singular feature weights. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target
open scoped RealInnerProductSpace
variable {n s d : ℕ} {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def kernelCoordinates (O : Space n →L[ℝ] F) :
    Space (Module.finrank ℝ O.toLinearMap.ker) →ₗᵢ[ℝ] Space n :=
  O.toLinearMap.ker.subtypeₗᵢ.comp (stdOrthonormalBasis ℝ O.toLinearMap.ker).repr.symm.toLinearIsometry

theorem kernelCoordinates_range (O : Space n →L[ℝ] F) :
    (kernelCoordinates O).toLinearMap.range = O.toLinearMap.ker := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ((stdOrthonormalBasis ℝ O.toLinearMap.ker).repr.symm u).property
  · intro hx
    let u : O.toLinearMap.ker := ⟨x,hx⟩
    refine ⟨(stdOrthonormalBasis ℝ O.toLinearMap.ker).repr u,?_⟩
    change (((stdOrthonormalBasis ℝ O.toLinearMap.ker).repr.symm
      ((stdOrthonormalBasis ℝ O.toLinearMap.ker).repr u) : O.toLinearMap.ker) : Space n) = x
    simp [u]

abbrev ZeroCoefficients (s : ℕ) := ℝ × (Fin s → ℝ)

def noNoise (p : ZeroCoefficients s) : FeatureCoefficients s := (p.1,0,p.2)

def reducedSet (N : Space d →ₗᵢ[ℝ] Space n) (J : Space n →L[ℝ] Space s)
    (B : Set (Fin s → ℝ)) (M : ℝ) : Set (Endom d) :=
  {U | U.IsPositive ∧ traceVal U ≤ M^2 ∧ squareMoment (J.comp N.toContinuousLinearMap) U ∈ B}

def reducedFeasible (N : Space d →ₗᵢ[ℝ] Space n) (J : Space n →L[ℝ] Space s)
    (T : Space n →L[ℝ] G) (p : ZeroCoefficients s) : Prop :=
  0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧
    (compression N.toContinuousLinearMap (priorOperator J (noNoise p)) -
      (T.comp N.toContinuousLinearMap).adjoint.comp (T.comp N.toContinuousLinearMap)).IsPositive

def reducedCost (B : Set (Fin s → ℝ)) (M : ℝ) (p : ZeroCoefficients s) :=
  M^2*p.1 + featureSupport B p.2

theorem compressed_prior (N : Space d →ₗᵢ[ℝ] Space n) (J : Space n →L[ℝ] Space s) (p : FeatureCoefficients s) :
    compression N.toContinuousLinearMap (priorOperator J p) = priorOperator (J.comp N.toContinuousLinearMap) p := by
  apply ContinuousLinearMap.ext
  intro u
  simp [compression,priorOperator,ContinuousLinearMap.adjoint_comp]

theorem reduced_set_eq (N : Space d →ₗᵢ[ℝ] Space n) (J : Space n →L[ℝ] Space s)
    (B : Set (Fin s → ℝ)) (M : ℝ) : reducedSet N J B M =
      primalSet (J.comp N.toContinuousLinearMap) (0 : Endom d) B M 1 := by
  ext U
  simp [reducedSet,primalSet,gramTrace,tracePair]

/-- Both reduced programs attain the same value, including a zero-dimensional kernel. -/
theorem reduced_duality (N : Space d →ₗᵢ[ℝ] Space n) (J : Space n →L[ℝ] Space s) (T : Space n →L[ℝ] G)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {M : ℝ} (hM : 0 < M) :
    let B := coordinateSquares S
    let K := reducedSet N J B M
    let scores := gramTrace (T.comp N.toContinuousLinearMap) '' K
    IsGreatest scores (sSup scores) ∧ IsLeast (reducedCost B M '' {p | reducedFeasible N J T p}) (sSup scores) := by
  intro B K scores
  let J' := J.comp N.toContinuousLinearMap
  let T' := T.comp N.toContinuousLinearMap
  let O' := (0 : Endom d)
  obtain ⟨b,hb,hp⟩ := square_interior_positive hc hsym hne
  obtain ⟨V,hV,q,hd,hmax,hmin,eq⟩ := strong_duality J' O' T' (coordinateSquares_compact hS) hv hb hp
    (coordinateSquares_down solid) hM (show (0:ℝ)<1 by norm_num)
  have sets : K = primalSet J' O' B M 1 := reduced_set_eq _ _ _ _
  have eqopt : sSup scores = gramTrace T' V := by
    change sSup (gramTrace T' '' K) = _
    rw [sets]; exact hmax.csSup_eq
  rw [eqopt]
  constructor
  · change IsGreatest (gramTrace T' '' K) _
    rwa [sets]
  have equiv (p : ZeroCoefficients s) : reducedFeasible N J T p ↔ dualFeasible J' O' T' (noNoise p) := by
    unfold reducedFeasible
    rw [compressed_prior]
    simp [dualFeasible,featureOperator,priorOperator,J',T',O',noNoise]
  have lower (p : ZeroCoefficients s) (h : reducedFeasible N J T p) : gramTrace T' V ≤ reducedCost B M p := by
    simpa [reducedCost,dualValue,noNoise] using weak_duality J' O' T' (coordinateSquares_compact hS) hV ((equiv p).mp h)
  let p : ZeroCoefficients s := (q.1,q.2.2)
  have h : reducedFeasible N J T p := by
    apply (equiv p).mpr
    obtain ⟨hl,hm,hw,hdom⟩ := hd
    refine ⟨hl,le_rfl,hw,?_⟩
    simpa [featureOperator,O',noNoise,p] using hdom
  have upper : reducedCost B M p ≤ gramTrace T' V := by
    rw [←eq]
    change M^2*q.1+featureSupport B q.2.2 ≤ M^2*q.1+featureSupport B q.2.2+q.2.1*1^2
    nlinarith only [hd.2.1]
  refine ⟨⟨p,h,upper.antisymm (lower p h)⟩,?_⟩
  rintro _ ⟨p,h,rfl⟩
  exact lower p h

/-- Every reduced dual pair certifies the particular noiseless decoder of (upper:zero-decoder). -/
theorem reduced_decoder_certificate (N : Space d →ₗᵢ[ℝ] Space n) (J : Space n →L[ℝ] Space s)
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) (hr : N.toLinearMap.range=O.toLinearMap.ker)
    {S : Set (Space s)} (hc : IsCompact S) {M : ℝ} (hM : 0 ≤ M) {p : ZeroCoefficients s}
    (hd : reducedFeasible N J T p) :
    VectorRisk.bounds {x | ‖x‖ ≤ M ∧ J x ∈ S} O T 0
      (compressedDecoder N.toContinuousLinearMap (priorOperator J (noNoise p)) O T)
      (Real.sqrt (reducedCost (coordinateSquares S) M p)) := by
  obtain ⟨hl,hw,hdom⟩ := hd
  let H := priorOperator J (noNoise p)
  have dom (u : Space d) : ‖T (N u)‖^2 ≤ ⟪N u,H (N u)⟫ := by
    have e := hdom.inner_nonneg_right u
    change 0 ≤ ⟪u,N.toContinuousLinearMap.adjoint (H (N u)) -
      (T.comp N.toContinuousLinearMap).adjoint (T (N u))⟫ at e
    rw [inner_sub_right,N.toContinuousLinearMap.adjoint_inner_right,
      (T.comp N.toContinuousLinearMap).adjoint_inner_right] at e
    change 0 ≤ ⟪N u,H (N u)⟫-⟪T (N u),T (N u)⟫ at e
    rwa [real_inner_self_eq_norm_sq,sub_nonneg] at e
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rintro x ⟨hx,hjx⟩ e he
  have hz : e=0 := norm_le_zero_iff.mp he
  rw [hz,add_zero,norm_sub_rev]
  have bound := zero_decoder_energy N.toContinuousLinearMap H O T (priorOperator_positive J _ hl hw) hr dom x
  rw [show H=priorOperator J (noNoise p) from rfl,priorOperator_form] at bound
  let b := fun i => ((J x) i)^2
  have hb : b ∈ coordinateSquares S := ⟨J x,hjx,rfl⟩
  have cost := (featureBudget_le_iff (coordinateSquares_compact hc) ⟨_,hb⟩ (noNoise p) M 0
    (reducedCost (coordinateSquares S) M p)).mpr (by simp [reducedCost,noNoise]) b hb
  simp only [featureBudget,noNoise,zero_mul,add_zero] at cost bound
  have hb' := bound.trans (show p.1*‖x‖^2+∑ i,p.2 i*((J x) i)^2 ≤ _ from
    (add_le_add (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM).mpr hx) hl) le_rfl).trans cost)
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hb')).mpr hb'
end Paper.Moment
