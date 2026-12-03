import Paper.Theorem10_1
import Paper.RecoveryTransfer

/-! Corollary 10.3, with the Gaussian error guarantee for the decoder selected at any maximizing operator. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target
open scoped Pointwise
variable {n s : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F]

/-- Every frame minimizing the primal relaxation has an optimal dual decoder.
For every such dual decoder the error is controlled by the infimum over competing target risks. -/
theorem optimal_frame_certificate (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {q : ℕ} (U : Space q →ₗᵢ[ℝ] Space n)
    (opt : IsLeast (Set.range (fun W : Space q →ₗᵢ[ℝ] Space n =>
      primalOpt J O W.toContinuousLinearMap.adjoint (coordinateSquares S) M ε))
      (primalOpt J O U.toContinuousLinearMap.adjoint (coordinateSquares S) M ε))
    {K : Set (Space n)} (hK : IsCompact K) (hn : K.Nonempty) {κ C : ℝ} (hκ : 1 ≤ κ)
    (hg : gaussianGaugeBound S C) (inner : convexHull ℝ K ⊆ {x | ‖x‖ ≤ M ∧ J x ∈ S})
    (outer : {x | ‖x‖ ≤ M ∧ J x ∈ S} ⊆ κ • halfDiff K) :
    let B := coordinateSquares S
    let T := U.toContinuousLinearMap.adjoint
    let costs := dualValue B M ε '' {p | dualFeasible J O T p}
    IsLeast costs (primalOpt J O T B M ε) ∧
      ∀ p, dualFeasible J O T p → dualValue B M ε p = primalOpt J O T B M ε →
        VectorRisk.bounds K O T ε (Ellipsoid.quadraticDecoder (priorOperator J p) O T p.2.1)
          (κ*Real.sqrt (2+C^2)*sInf (Set.range (fun W : Space q →ₗᵢ[ℝ] Space n =>
            VectorRisk.risk K O W.toContinuousLinearMap.adjoint ε))) := by
  intro B T costs
  let t := κ*Real.sqrt (2+C^2)
  have ht : 0 < t := mul_pos (zero_lt_one.trans_le hκ) (Real.sqrt_pos.mpr (by positivity))
  let r := fun W : Space q →ₗᵢ[ℝ] Space n => VectorRisk.risk K O W.toContinuousLinearMap.adjoint ε
  have hnoise : ε/κ ≤ ε := div_le_self hε.le hκ
  have all (W : Space q →ₗᵢ[ℝ] Space n) : Real.sqrt (primalOpt J O T B M ε) ≤ t*r W := by
    apply (Real.sqrt_le_sqrt (opt.2 ⟨W,rfl⟩)).trans
    apply (gaussian_risk_positive J O W.toContinuousLinearMap.adjoint hS hc hsym hne solid hv
      hK hn hM hε hκ hg outer).trans
    exact mul_le_mul_of_nonneg_left (VectorRisk.risk_mono hK (Subset.rfl (s := K)) O _ hnoise) ht.le
  have allinf : Real.sqrt (primalOpt J O T B M ε) ≤ t*sInf (Set.range r) := by
    rw [mul_comm t,←div_le_iff₀ ht]
    apply le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨U⟩)
    rintro _ ⟨W,rfl⟩
    exact (div_le_iff₀ ht).mpr (by simpa [mul_comm] using all W)
  obtain ⟨_,hd,hcert⟩ := square_moment_recovery J O T hS hc hsym hne solid hv hM hε
  refine ⟨hd,fun p hp he => ?_⟩
  obtain ⟨h0,h⟩ := hcert p hp he
  exact ⟨h0.trans allinf,fun x hx e hnoise => (h x (inner (subset_convexHull ℝ K hx)) e hnoise).trans allinf⟩

theorem theorem_10_3 (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (k : Fin n) :
    let B := coordinateSquares S
    let Q := featureFamily J O B M ε
    let eig := familyEigenvalue Q (featureFamily_positive J O B M ε) k
    let val := fun U : Space (k.val+1) →ₗᵢ[ℝ] Space n => primalOpt J O U.toContinuousLinearMap.adjoint B M ε
    IsCompact Q ∧ (∃ H : Q, ∀ A : Q, eig A ≤ eig H) ∧
    ∀ H : Q, (∀ A : Q, eig A ≤ eig H) →
      0 < eig H ∧ IsLeast (Set.range val) (eig H)⁻¹ ∧
      ∀ (v : Fin n → Space n) (fr : OrderedFrame H.val v (fun j =>
          familyEigenvalue Q (featureFamily_positive J O B M ε) j H)),
        let U := leadingColumns fr.1 k
        let T := U.toContinuousLinearMap.adjoint
        val U=(eig H)⁻¹ ∧
          ∀ (K : Set (Space n)) (κ C : ℝ), IsCompact K → K.Nonempty → 1 ≤ κ →
            gaussianGaugeBound S C → convexHull ℝ K ⊆ {x | ‖x‖ ≤ M ∧ J x ∈ S} →
            {x | ‖x‖ ≤ M ∧ J x ∈ S} ⊆ κ • halfDiff K →
            ∃ p, dualFeasible J O T p ∧ dualValue B M ε p = val U ∧
              VectorRisk.bounds K O T ε (Ellipsoid.quadraticDecoder (priorOperator J p) O T p.2.1)
                (κ*Real.sqrt (2+C^2)*sInf (Set.range (fun W : Space (k.val+1) →ₗᵢ[ℝ] Space n =>
                  VectorRisk.risk K O W.toContinuousLinearMap.adjoint ε))) := by
  intro B Q eig val
  obtain ⟨hcomp,A,hA,hpos,hsel⟩ := primal_feature_selection J O hS hc hsym hne solid hv hM hε k
  have frame := canonical_frame A.val (featureFamily_positive J O B M ε _ A.property).isSymmetric
  have least := (hsel _ frame).2
  refine ⟨hcomp,⟨A,hA⟩,fun H hH => ?_⟩
  have eqe : eig A=eig H := (hH A).antisymm (hA H)
  have hp : 0 < eig H := eqe ▸ hpos
  have hmin : IsLeast (Set.range val) (eig H)⁻¹ := eqe ▸ least
  refine ⟨hp,hmin,fun v fr => ?_⟩
  intro U T
  have feasible : (eig H)⁻¹ ∈ familyCosts Q U := by
    refine ⟨inv_nonneg.mpr hp.le,H.val,H.property,?_⟩
    apply dominates_leading ((featureFamily_positive J O B M ε H.val H.property).smul_of_nonneg (inv_nonneg.mpr hp.le))
      (scaled_frame fr (inv_nonneg.mpr hp.le)) k
    change 1 ≤ (eig H)⁻¹*eig H
    rw [inv_mul_cancel₀ hp.ne']
  obtain ⟨b,hb,hbpos⟩ := square_interior_positive hc hsym hne
  have feq : featureDualOpt J O B M ε U=sInf (familyCosts Q U) := by
    rw [←featureCosts_eq J O hb hbpos hM hε k U]
    unfold featureDualOpt featureCosts
    simp only [B,featureBudget_le_iff (coordinateSquares_compact hS) ⟨b,hb⟩]
  have upper : val U ≤ (eig H)⁻¹ := by
    change primalOpt J O U.toContinuousLinearMap.adjoint (coordinateSquares S) M ε ≤ _
    rw [←frame_primal_eq_dual J O hS hc hsym hne solid hv hM hε,feq]
    exact csInf_le (show BddBelow (familyCosts Q U) from ⟨0,fun _ h => h.1⟩) feasible
  have attained := upper.antisymm (hmin.2 ⟨U,rfl⟩)
  refine ⟨attained,?_⟩
  intro K κ C hK hn hκ hg hi ho
  obtain ⟨least,all⟩ := optimal_frame_certificate J O hS hc hsym hne solid hv hM hε U
    (show IsLeast (Set.range val) (val U) from attained.symm ▸ hmin) hK hn hκ hg hi ho
  obtain ⟨p,hp,he⟩ := least.1
  exact ⟨p,hp,he,all p hp he⟩
end Paper.Moment
