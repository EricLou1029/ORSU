import Paper.GaussianComparison

/-! Gaussian recovery from a compact state class and its symmetric difference body. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target MeasureTheory
open scoped Pointwise
variable {n s d : ℕ} {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace F] [MeasurableSpace G]

private theorem envelope_risk (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    {S : Set (Space s)} {K : Set (Space n)} (hK : IsCompact K) (hn : K.Nonempty)
    {M ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 < κ)
    (henv : {x | ‖x‖ ≤ M ∧ J x ∈ S} ⊆ κ • halfDiff K) :
    0 ≤ VectorRisk.risk K O T (ε/κ) ∧
      ∀ x, ‖x‖ ≤ M → J x ∈ S → ‖O x‖ ≤ ε → ‖T x‖ ≤ κ*VectorRisk.risk K O T (ε/κ) := by
  constructor
  · simpa using VectorRisk.ambiguity_le_vector_risk hK O T (halfDiff_zero hn)
      (by simpa using div_nonneg hε hκ.le : ‖O 0‖ ≤ ε/κ)
  intro x hx hj ho
  obtain ⟨z,hz,rfl⟩ := henv ⟨hx,hj⟩
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hκ] at ho ⊢
  apply mul_le_mul_of_nonneg_left _ hκ.le
  exact VectorRisk.ambiguity_le_vector_risk hK O T hz ((le_div_iff₀ hκ).mpr (by simpa [mul_comm] using ho))

/-- Theorem 10.1, positive-noise primal value versus the unrestricted Borel risk. -/
theorem gaussian_risk_positive (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {K : Set (Space n)} (hK : IsCompact K) (hn : K.Nonempty)
    {M ε κ C : ℝ} (hM : 0 < M) (hε : 0 < ε) (hκ : 1 ≤ κ) (hg : gaussianGaugeBound S C)
    (henv : {x | ‖x‖ ≤ M ∧ J x ∈ S} ⊆ κ • halfDiff K) :
    Real.sqrt (primalOpt J O T (coordinateSquares S) M ε) ≤
      κ * Real.sqrt (2+C^2) * VectorRisk.risk K O T (ε/κ) := by
  let R := VectorRisk.risk K O T (ε/κ)
  obtain ⟨hnR,hbound⟩ := envelope_risk J O T hK hn hε.le (lt_of_lt_of_le zero_lt_one hκ) henv
  obtain ⟨V,hV,eq⟩ := (square_moment_recovery J O T hS hc hsym hne solid hv hM hε).1.1
  have bound := gaussian_comparison J O T hS hc (prior_nhds hc hsym hne) solid hg hM hε.le
    (mul_nonneg (zero_le_one.trans hκ) hnR) (fun h => (hε.ne' h).elim) hbound hV
  rw [if_neg hε.ne',show (1:ℝ)+1=2 by norm_num,eq] at bound
  apply (Real.sqrt_le_sqrt bound).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (zero_le_one.trans hκ) hnR)]
  ring

/-- The reduced Gaussian on the observation kernel gives the zero-noise coefficient
κ√(1+C²). The formula holds with any orthonormal choice of kernel coordinates. -/
theorem gaussian_risk_zero (N : Space d →ₗᵢ[ℝ] Space n) (J : Space n →L[ℝ] Space s)
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) (hker : N.toLinearMap.range=O.toLinearMap.ker)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (hv : Convex ℝ (coordinateSquares S)) {K : Set (Space n)} (hK : IsCompact K) (hn : K.Nonempty)
    {M κ C : ℝ} (hM : 0 < M) (hκ : 1 ≤ κ) (hg : gaussianGaugeBound S C)
    (henv : {x | ‖x‖ ≤ M ∧ J x ∈ S} ⊆ κ • halfDiff K) :
    Real.sqrt (sSup (gramTrace (T.comp N.toContinuousLinearMap) '' reducedSet N J (coordinateSquares S) M)) ≤
      κ * Real.sqrt (1+C^2) * VectorRisk.risk K O T 0 := by
  let J' := J.comp N.toContinuousLinearMap
  let T' := T.comp N.toContinuousLinearMap
  obtain ⟨hnR,hbound⟩ := envelope_risk J O T hK hn (ε := 0) le_rfl (lt_of_lt_of_le zero_lt_one hκ) henv
  rw [zero_div] at hnR hbound
  obtain ⟨V,hV,eq⟩ := (reduced_duality N J T hS hc hsym hne solid hv hM).1.1
  have hpr : V ∈ primalSet J' (0 : Endom d) (coordinateSquares S) M 0 := by
    exact ⟨hV.1,hV.2.1,by simp [gramTrace,tracePair],hV.2.2⟩
  have hh (u : Space d) (hu : ‖u‖ ≤ M) (hj : J' u ∈ S) (_ho : ‖(0 : Endom d) u‖ ≤ 0) :
      ‖T' u‖ ≤ κ*VectorRisk.risk K O T 0 := by
    have hk : N u ∈ O.toLinearMap.ker := hker ▸ (show N u ∈ N.toLinearMap.range from ⟨u,rfl⟩)
    exact hbound (N u) (by rwa [N.norm_map]) hj (by rw [show O (N u)=0 from hk,norm_zero])
  have bound := gaussian_comparison J' (0 : Endom d) T' hS hc (prior_nhds hc hsym hne) solid hg hM le_rfl
    (mul_nonneg (zero_le_one.trans hκ) hnR) (fun _ => rfl) hh hpr
  rw [if_pos rfl,add_zero,show gramTrace T' V=_ from eq] at bound
  apply (Real.sqrt_le_sqrt bound).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg (zero_le_one.trans hκ) hnR)]
  ring
end Paper.Moment
