import Paper.MomentDuality
import Paper.Ellipsoid

/-! The optimal moment certificate and the primal target-selection formula in §10. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target
open scoped RealInnerProductSpace
variable {n s : ℕ} {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def primalOpt (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    (B : Set (Fin s → ℝ)) (M ε : ℝ) := sSup (gramTrace T '' primalSet J O B M ε)

theorem coordinateSquares_down {S : Set (Space s)}
    (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S) :
    ∀ b ∈ coordinateSquares S, ∀ u : Fin s → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ b i) → u ∈ coordinateSquares S := by
  intro b hb u hu
  apply (coordinateSquares_sqrt solid _).mpr
  refine ⟨fun i => (hu i).1,solid _ ((coordinateSquares_sqrt solid _).mp hb).2 _ (fun i => ?_)⟩
  change |√(u i)| ≤ |√(b i)|
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt (hu i).2

def priorOperator (J : Space n →L[ℝ] Space s) (p : FeatureCoefficients s) : Endom n :=
  p.1 • ContinuousLinearMap.id ℝ _ +
    J.adjoint.comp ((Sylvester.diagonal (EuclideanSpace.basisFun (Fin s) ℝ) p.2.2).comp J)

theorem priorOperator_positive (J : Space n →L[ℝ] Space s) (p : FeatureCoefficients s)
    (hl : 0 ≤ p.1) (hw : ∀ i, 0 ≤ p.2.2 i) : (priorOperator J p).IsPositive := by
  have diag : (Sylvester.diagonal (EuclideanSpace.basisFun (Fin s) ℝ) p.2.2).IsPositive :=
    ContinuousLinearMap.isPositive_sum _ (fun i _ =>
      (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (hw i))
  exact (ContinuousLinearMap.isPositive_id.smul_of_nonneg hl).add (diag.adjoint_conj J)

theorem priorOperator_form (J : Space n →L[ℝ] Space s) (p : FeatureCoefficients s) (x : Space n) :
    ⟪x,priorOperator J p x⟫ = p.1*‖x‖^2+∑ i, p.2.2 i*((J x) i)^2 := by
  have h := featureOperator_form J (0 : Space n →L[ℝ] Space n) p x
  simpa [featureOperator,priorOperator] using h

/-- Every feasible dual triple yields the stated pseudoinverse decoder error certificate. -/
theorem decoder_certificate (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    {S : Set (Space s)} (hc : IsCompact S) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    {p : FeatureCoefficients s} (hd : dualFeasible J O T p) :
    VectorRisk.bounds {x | ‖x‖ ≤ M ∧ J x ∈ S} O T ε (Ellipsoid.quadraticDecoder (priorOperator J p) O T p.2.1)
      (Real.sqrt (dualValue (coordinateSquares S) M ε p)) := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rintro x ⟨hx,hjx⟩ e he
  obtain ⟨hl,hm,hw,hd⟩ := hd
  have err := Ellipsoid.quadratic_decoder_bound (priorOperator J p) O T hm (priorOperator_positive J p hl hw) hd x e
  rw [priorOperator_form] at err
  let b := fun i => ((J x) i)^2
  have hb : b ∈ coordinateSquares S := ⟨J x,hjx,rfl⟩
  have hb' := (featureBudget_le_iff (coordinateSquares_compact hc) ⟨_,hb⟩ p M ε
    (dualValue (coordinateSquares S) M ε p)).mpr le_rfl b hb
  change p.1*M^2+p.2.1*ε^2+∑ i, p.2.2 i*((J x) i)^2 ≤ _ at hb'
  rw [norm_sub_rev]
  have hbound := calc
    _ ≤ _ := err
    _ ≤ dualValue (coordinateSquares S) M ε p := by
      linarith only [hb',mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hM).mpr hx) hl,
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hε).mpr he) hm]
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hbound)).mpr hbound

/-- Theorem 10.1, positive-noise convex conclusions, including each optimal dual decoder. -/
theorem square_moment_recovery (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    let B := coordinateSquares S
    let opt := primalOpt J O T B M ε
    IsGreatest (gramTrace T '' primalSet J O B M ε) opt ∧
      IsLeast (dualValue B M ε '' {p | dualFeasible J O T p}) opt ∧
      ∀ p, dualFeasible J O T p → dualValue B M ε p = opt →
        VectorRisk.bounds {x | ‖x‖ ≤ M ∧ J x ∈ S} O T ε
          (Ellipsoid.quadraticDecoder (priorOperator J p) O T p.2.1) (Real.sqrt opt) := by
  intro B opt
  obtain ⟨b,hb,hp⟩ := square_interior_positive hc hsym hne
  obtain ⟨V,hV,p,hd,hmax,hmin,he⟩ := strong_duality J O T (coordinateSquares_compact hS) hv hb hp
    (coordinateSquares_down solid) hM hε
  have eq : opt = gramTrace T V := hmax.csSup_eq
  refine ⟨eq ▸ hmax,eq ▸ hmin,?_⟩
  intro p hd he
  rw [←he]
  exact decoder_certificate J O T hS hM.le hε.le hd

theorem frame_primal_eq_dual (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {q : ℕ} (U : Space q →ₗᵢ[ℝ] Space n) :
    featureDualOpt J O (coordinateSquares S) M ε U =
      primalOpt J O U.toContinuousLinearMap.adjoint (coordinateSquares S) M ε := by
  let T := U.toContinuousLinearMap.adjoint
  have hh := (square_moment_recovery J O T hS hc hsym hne solid hv hM hε).2.1
  unfold featureDualOpt
  apply IsLeast.csInf_eq
  obtain ⟨⟨p,hd,he⟩,hall⟩ := hh
  have eq : T.adjoint = U.toContinuousLinearMap := U.toContinuousLinearMap.adjoint_adjoint
  refine ⟨⟨p,hd.1,hd.2.1,hd.2.2.1,he.le,?_⟩,?_⟩
  · have hdom := hd.2.2.2
    rw [eq] at hdom
    exact hdom
  · rintro t ⟨a,hl,hm,hw,hval,hdom⟩
    apply le_trans _ hval
    exact hall ⟨a,⟨hl,hm,hw,eq.symm ▸ hdom⟩,rfl⟩

/-- Target selection for the primal moment value and any maximizing leading eigenspace. -/
theorem primal_feature_selection (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (k : Fin n) :
    let B := coordinateSquares S
    let Q := featureFamily J O B M ε
    let eig := familyEigenvalue Q (featureFamily_positive J O B M ε) k
    IsCompact Q ∧ ∃ H : Q, (∀ A : Q, eig A ≤ eig H) ∧ 0 < eig H ∧
      ∀ (v : Fin n → Space n) (fr : OrderedFrame H.val v (fun j =>
          familyEigenvalue Q (featureFamily_positive J O B M ε) j H)),
        primalOpt J O (leadingColumns fr.1 k).toContinuousLinearMap.adjoint B M ε = (eig H)⁻¹ ∧
          IsLeast (Set.range (fun U : Space (k.val+1) →ₗᵢ[ℝ] Space n =>
            primalOpt J O U.toContinuousLinearMap.adjoint B M ε)) (eig H)⁻¹ := by
  simpa only [frame_primal_eq_dual J O hS hc hsym hne solid hv hM hε] using
    square_budget_selection J O hS hc hsym hne hM hε k

end Paper.Moment
