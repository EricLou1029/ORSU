import Paper.JointMomentModel

/-! The exact diagonal-square constraint on the full joint-body moment matrix. -/
noncomputable section
namespace Paper.JointMoment
open Set Real ScalarPrice GaussianClip Moment ExactLifts SpectralRecovery MeasureTheory ProbabilityTheory
  Target JointOuter DeepOuter OuterNesting PaperGeometry Matrix
open scoped RealInnerProductSpace
variable {n r s : ℕ} {v : Fin n → Space n}

theorem total_variance (E : Space n ≃ₗᵢ[ℝ] Space n) {V : Endom n} (hp : V.IsPositive) :
    ∑ i,squareMoment E.toContinuousLinearEquiv.toContinuousLinearMap V i=traceVal V := by
  let J := E.toContinuousLinearEquiv.toContinuousLinearMap
  let μ := momentGaussian V hp
  have ig (i : Fin n) : Integrable (fun x => ((J x) i)^2) μ := by
    have h := gaussian_sq_integrable μ ((EuclideanSpace.proj (𝕜:=ℝ) i).comp J)
    simpa [Real.norm_eq_abs] using h
  change (∑ i,squareMoment J V i)=_
  simp_rw [←momentGaussian_coordinate V hp J]
  rw [←integral_finsetSum _ (fun i _=>ig i),←momentGaussian_trace V hp]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => (EuclideanSpace.real_norm_sq_eq (E x)).symm.trans (by rw [E.norm_map]))

theorem joint_moment_blocks (hv : Orthonormal ℝ v) (I : Fin r ⊕ Fin s ≃ Fin n)
    (a : Fin n → ℝ) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) {V : Endom n} (hp : V.IsPositive) :
    let E := (frameBasis hv).repr
    let C := E.symm ⁻¹' jointBody hv I a δ M
    let z := squareMoment E.toContinuousLinearEquiv.toContinuousLinearMap V
    let G := gapMatrix (fun i=>a (I (.inl i))) (fun j=>a (I (.inr j)))
    z∈coordinateSquares C ↔ traceVal V≤M^2 ∧
      ∃ u : Vec r,(∀ i,0≤u i) ∧ ∑ i,u i≤M^2 ∧ ∃ Q : Fin s → Mat r r,
        (∀ j,(Q j).PosSemidef) ∧ (diagonal u-∑ j,Q j).PosSemidef ∧
        ((2*δ)^2 • diagonal u-∑ j,conjugateRow (G j) (Q j)).PosSemidef ∧
        ∀ j,z (I (.inr j))≤quad (Q j) 1 := by
  intro E C z G
  let y : Space n := WithLp.toLp 2 (fun i=>√(z i))
  have zp : ∀ i,0≤z i := squareMoment_nonneg _ hp
  have c (x : Space n) i : ⟪v i,E.symm x⟫=x i := by
    rw [←frameBasis_apply hv,←OrthonormalBasis.repr_apply_apply]
    exact congrArg (fun w : Space n => w i) (E.apply_symm_apply x)
  have so (x : Space n) (hx : x∈C) (y : Space n) (h : ∀ i,|y i|≤|x i|) : y∈C :=
    opBody_nominal_solid hv I _ _ hd hm _ hx _ (fun i => by simpa only [c] using h i)
  have eq : ‖E.symm y‖^2=traceVal V := by
    rw [E.symm.norm_map,EuclideanSpace.real_norm_sq_eq,←total_variance E hp]
    exact Finset.sum_congr rfl (fun i _=>Real.sq_sqrt (zp i))
  rw [coordinateSquares_sqrt so]
  change ( _ ∧ E.symm y∈jointBody hv I a δ M ) ↔ _
  rw [and_iff_right zp, jointBody,opBody_iff_tailFactors _ _ _ hd hm,tailFactors_iff_rows,tailRows_iff_square]
  apply and_congr
  · rw [←eq]; exact (sq_le_sq₀ (norm_nonneg _) hm).symm
  · unfold jointSquare; simp only [tail_coordinate,c]
    have a' (i) : (y i)^2=z i := Real.sq_sqrt (zp i)
    simp only [a',G]
end Paper.JointMoment
