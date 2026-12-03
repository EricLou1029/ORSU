import Paper

noncomputable section
namespace FreshLate
open Paper ScalarPrice Set
open scoped Pointwise BigOperators ENNReal

-- A nonempty deep tail has an index attaining the minimum gap.
theorem rescaling_without_minimizer {n r s t : ℕ} {A : Endom n} {v : Fin n → Space n}
    {a : Fin n → ℝ} (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0<δ) (hm : 0<M) (ι : Fin t ↪ Fin s)
    (rows : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (nonempty : 0<t) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let B := Threshold.cauchy g (fun i => a (idx (.inl i))-a k)
    let image := RescaledTail.rescale (frameSplit hf.1 idx) ι g δ M '' covarianceClass A k δ M
    ∃ j, (∀ i, g j ≤ g i) ∧
      2/Real.sqrt 5 < (Real.sqrt (1+(δ/g j)^2))⁻¹ ∧
      (Real.sqrt (1+(δ/g j)^2))⁻¹ • ExactLifts.schurBody B ⊆ image ∧
      image ⊆ (2:ℝ) • ExactLifts.schurBody B := by
  intro g B image
  obtain ⟨j,_,le⟩ := Finset.exists_min_image Finset.univ g
    (show Finset.univ.Nonempty from ⟨⟨0,nonempty⟩,Finset.mem_univ _⟩)
  have hj : ∀ i,g j≤g i := fun i => le i (Finset.mem_univ i)
  exact ⟨j,hj,RescaledTail.rescaled_tail_image hA hf k idx hh ht hd hm ι rows j hj⟩

-- The prescribed-radius bound uses one observation map and one target map for each net radius.
theorem fixed_rho_witness {n s : ℕ} (hs : 0<s) {ρ c η M : ℝ}
    (hr : 0<ρ) (hr1 : ρ≤1) (hc : 0<c) (hc1 : c≤1) (hη : 0<η) (hM : 0<M)
    {K : Set (Space n)} (compact : IsCompact K) (Q : Space n →L[ℝ] Space ⌈(1+2/ρ)^s⌉₊)
    (inner : CubeRecovery.cube _ c ⊆ Q '' K) (outer : Q '' K ⊆ CubeRecovery.cube _ 1)
    (noise : (η*M)*‖Q‖≤(1+η)/518) :
    ∃ O : Space n →L[ℝ] Space (⌈(1+2/ρ)^s⌉₊-s), ∃ T : Space n →L[ℝ] Space s,
      ‖O‖=1 ∧ Function.Surjective O ∧ ‖T‖=1 ∧
      0<VectorRisk.risk K O T (η*M) ∧
      c*(1-ρ^2/2)*sphericalConstant s/
        (Real.sqrt (2*(s:ℝ)/(s+1:ℝ))*(1+(1+η)/518)) ≤
         VectorRisk.linearRisk K O T (η*M)/VectorRisk.risk K O T (η*M) := by
  obtain ⟨O,T,no,sur,nt,_,q⟩ :=
    CubeRecovery.recovery_from_cube_image compact hs hr hr1 hc hc1 Q inner outer
  obtain ⟨positive,lb⟩ := q _ (mul_pos hη hM).le
  refine ⟨O,T,no,sur,nt,positive,le_trans ?_ lb⟩
  apply div_le_div_of_nonneg_left
  · have hsq := (sq_le_sq₀ hr.le zero_le_one).mpr hr1
    exact mul_nonneg (mul_nonneg hc.le (by nlinarith)) (sphericalConstant_pos hs).le
  · positivity
  · exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

-- The same extension satisfies both bounds on the original normed space.
theorem extension_two_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {n p : ℕ} (coords : X ≃L[ℝ] Space n)
    (E : Submodule ℝ X) (f : E →L[ℝ] Space p)
    (solid : ∀ x ∈ coords '' Metric.closedBall (0:X) 1, ∀ y : Space n,
      (∀ i, |y i| ≤ |x i|) → y ∈ coords '' Metric.closedBall (0:X) 1)
    (squares : Convex ℝ (Target.coordinateSquares (coords '' Metric.closedBall (0:X) 1))) :
    ∃ L : X →L[ℝ] Space p, (∀ x:E, L x=f x) ∧ ‖L‖≤Real.sqrt p*‖f‖ ∧
      ‖L‖≤4*Real.sqrt (1+Real.log ((Module.finrank ℝ (X ⧸ E):ℝ)+1))*‖f‖ := by
  obtain ⟨L,restrict,bd⟩ := Codimension.theorem_10_4 coords E f solid squares
  have nonneg : 0 ≤ ‖f‖ := f.opNorm_nonneg
  exact ⟨L,restrict,bd.trans (mul_le_mul_of_nonneg_right (min_le_left ..) nonneg),
    bd.trans (mul_le_mul_of_nonneg_right (min_le_right ..) nonneg)⟩

-- The signed levels give the sum over k = ℓ + 2 through D.
theorem wavelet_readback (D : ℕ) (a : Fin D → ℝ) :
    (1/8:ℝ)*(∑ l : Fin (D-1),Real.sqrt (∑ k : Fin D,if l.val<k.val then (a k)^2 else 0)) ≤
      sSup ((fun z : ExactLifts.Vec (2^D-1) => ∑ j,Wavelet.midpointDirection a j*z j) ''
        ExactLifts.schurBody (TriangularLower.mask _)) := by
  exact Wavelet.midpoint_support D a

-- A maximizing operator and any associated eigenbasis give the certificate for every dual optimizer.
theorem selected_every_optimizer {n s m : ℕ} (J : Space n →L[ℝ] Space s)
    (O : Space n →L[ℝ] Space m) {S : Set (Space s)} (cp : IsCompact S)
    (cv : Convex ℝ S) (sym : ∀ x∈S, -x∈S) (inter : (interior S).Nonempty)
    (solid : ∀ x∈S, ∀ y : Space s, (∀ i, |y i|≤|x i|) → y∈S)
    (sq : Convex ℝ (Target.coordinateSquares S)) {M ε : ℝ} (mp : 0<M) (ep : 0<ε)
    (k : Fin n) :
    let B := Target.coordinateSquares S
    let Q := Target.featureFamily J O B M ε
    let eig := Target.familyEigenvalue Q (Target.featureFamily_positive J O B M ε) k
    ∀ H : Q, (∀ q : Q, eig q≤eig H) →
      ∀ (v : Fin n → Space n) (fr : OrderedFrame H.val v
        (fun i => Target.familyEigenvalue Q (Target.featureFamily_positive J O B M ε) i H)),
      let U := Target.leadingColumns fr.1 k
      let T := U.toContinuousLinearMap.adjoint
      ∀ (K : Set (Space n)) (κ C : ℝ), IsCompact K → K.Nonempty → 1≤κ →
      Moment.gaussianGaugeBound S C → convexHull ℝ K ⊆ {x | ‖x‖≤M ∧ J x∈S} →
      {x | ‖x‖≤M ∧ J x∈S} ⊆ κ • halfDiff K →
      ∀ z, Moment.dualFeasible J O T z → Moment.dualValue B M ε z=Moment.primalOpt J O T B M ε →
      VectorRisk.bounds K O T ε (Ellipsoid.quadraticDecoder (Moment.priorOperator J z) O T z.2.1)
        (κ*Real.sqrt (2+C^2)*sInf (Set.range (fun W : Space (k.val+1) →ₗᵢ[ℝ] Space n =>
          VectorRisk.risk K O W.toContinuousLinearMap.adjoint ε))) := by
  intro B Q eig H maxH v fr U T K κ C compact nonempty hk gau inner outer
  obtain ⟨_,_,all⟩ := Moment.theorem_10_3 J O cp cv sym inter solid sq mp ep k
  obtain ⟨_,least,eigen⟩ := all H maxH
  have eq : Moment.primalOpt J O T B M ε=(eig H)⁻¹ := (eigen v fr).1
  exact (Moment.optimal_frame_certificate J O cp cv sym inter solid sq mp ep U
    (by rw [eq]; exact least) compact nonempty hk gau inner outer).2

-- The covariance model determines the index sets and their enumerations.
theorem supplied_coordinates {n : ℕ} (k : Fin n) (a : Fin n → ℝ) (δ : ℝ) :
    ∃ r s t, ∃ idx : Fin r ⊕ Fin s ≃ Fin n, ∃ ι : Fin t ↪ Fin s,
      (∀ i, idx (.inl i) ≤ k) ∧ (∀ j, k < idx (.inr j)) ∧
      (∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) := by
  classical
  obtain ⟨r,s,idx,hh,ht⟩ := DeepOuter.exists_ref_indices k
  let J := {j : Fin s // a (idx (.inr j))<a k-2*δ}
  let ι : Fin (Fintype.card J) ↪ Fin s := (Fintype.equivFin J).symm.toEmbedding.trans
    (Function.Embedding.subtype _)
  refine ⟨r,s,_,idx,ι,hh,ht,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact ((Fintype.equivFin J).symm i).property
  · intro hj
    refine ⟨(Fintype.equivFin J) ⟨j,hj⟩,?_⟩
    change ((Fintype.equivFin J).symm ((Fintype.equivFin J) ⟨j,hj⟩)).val=j
    simp

-- The finite-coordinate conditions hold for j = k + 1.
theorem canonical_cut {n : ℕ} (k : Fin n) (next : k.val+1<n) :
    ∃ r s, ∃ idx : Fin r ⊕ Fin s ≃ Fin n, ∃ j : Fin n, j.val=k.val+1 ∧
      (∀ i, idx (.inl i) ≤ k) ∧ (∀ i, j ≤ idx (.inr i)) ∧ k < j := by
  obtain ⟨r,s,idx,hh,ht⟩ := DeepOuter.exists_ref_indices k
  let j : Fin n := ⟨k.val+1,next⟩
  exact ⟨r,s,idx,j,rfl,hh,fun i => Nat.succ_le_of_lt (ht i),Nat.lt_succ_self _⟩

#print axioms rescaling_without_minimizer
#print axioms fixed_rho_witness
#print axioms extension_two_bounds
#print axioms wavelet_readback
#print axioms selected_every_optimizer
#print axioms supplied_coordinates
#print axioms canonical_cut
end FreshLate
