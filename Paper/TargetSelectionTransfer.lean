import Paper.TargetSelectionZero
import Paper.UniformComparison

/-! The transfer of the selected target from the ellipsoid to the original
covariance uncertainty class, completing Theorem 3.5. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem selection_transfer (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (r k : Fin n) {δ M ε : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hε : 0 ≤ ε)
    (O : Space n →L[ℝ] F) (Ustar : Space (k.val+1) →ₗᵢ[ℝ] Space n) :
    let B := ellipsoidBeta a r δ
    let c := 2+2*B/Real.sqrt 3
    let S := recoveryEllipsoid (spectralDeficit v a r) B δ M
    let K := covarianceClass A r δ M
    let score := fun (C : Set (Space n)) (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) =>
      VectorRisk.risk C O U.toContinuousLinearMap.adjoint ε
    IsLeast (Set.range (fun U => (score S U)^2)) ((score S Ustar)^2) →
      score K Ustar ≤ score S Ustar ∧ score S Ustar ≤ c*sInf (Set.range (score K)) := by
  intro B c S K score hopt
  have hB : 0 < B := ellipsoidBeta_pos _ _ _
  have h1 : 1 ≤ c := by dsimp [c]; linarith [show 0 ≤ 2*B/Real.sqrt 3 by positivity]
  have hc : 0 < c := zero_lt_one.trans_le h1
  have he : ε ≤ c*ε := by nlinarith only [mul_le_mul_of_nonneg_right h1 hε]
  have rs (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) : 0 ≤ score S U :=
    Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  have comparison (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) :
      score K U ≤ score S U ∧ score S U ≤ c*score K U := by
    obtain ⟨_,_,_,hl,hu,_⟩ := uniform_recovery_comparison hA hf r hδ hM hε O U.toContinuousLinearMap.adjoint
    have hm := VectorRisk.risk_mono (recoveryEllipsoid_compact (spectralDeficit v a r)
      (δ := δ) hB.le hM.le) (Subset.rfl (s := S)) O U.toContinuousLinearMap.adjoint he
    have hhi : VectorRisk.risk S O U.toContinuousLinearMap.adjoint (c*ε) ≤ c*score K U := by
      have h := mul_le_mul_of_nonneg_left hl hc.le
      change c*(c⁻¹*_) ≤ _ at h
      rwa [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul] at h
    exact ⟨hu,hm.trans hhi⟩
  refine ⟨(comparison Ustar).1,?_⟩
  have inf : score S Ustar / c ≤ sInf (Set.range (score K)) := by
    apply le_csInf (s := Set.range (score K)) ⟨_,Ustar,rfl⟩
    rintro _ ⟨U,rfl⟩
    have lo := (sq_le_sq₀ (rs Ustar) (rs U)).mp (hopt.2 ⟨U,rfl⟩)
    apply (div_le_iff₀ hc).mpr
    simpa [mul_comm] using lo.trans (comparison U).2
  simpa [mul_comm] using (div_le_iff₀ hc).mp inf


/-- Covariance-model version of all positive-noise assertions in Theorem 3.5. -/
theorem covariance_selection_positive (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (r k : Fin n) {δ M ε : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hε : 0 < ε)
    (O : Space n →L[ℝ] F) :
    let B := ellipsoidBeta a r δ
    let c := 2+2*B/Real.sqrt 3
    let D := spectralDeficit v a r
    let W := recoveryWeight D B δ
    let R := recoveryRadius B M
    let S := recoveryEllipsoid D B δ M
    let K := covarianceClass A r δ M
    let ev := pencilEigenvalue W O (recoveryWeight_positive _ (ellipsoidBeta_pos a r δ).le) R ε k
    let score := fun (C : Set (Space n)) (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) =>
      VectorRisk.risk C O U.toContinuousLinearMap.adjoint ε
    ∃ θ ∈ Icc (0:ℝ) 1, IsMaxOn ev (Icc 0 1) θ ∧ 0 < ev θ ∧
      ∃ U : Space (k.val+1) →ₗᵢ[ℝ] Space n, (score S U)^2 = (ev θ)⁻¹ ∧
        IsLeast (Set.range (fun V => (score S V)^2)) ((ev θ)⁻¹) ∧
        score K U ≤ score S U ∧ score S U ≤ c*sInf (Set.range (score K)) := by
  intro B c D W R S K ev score
  have hB : 0 < B := ellipsoidBeta_pos _ _ _
  have hW : W.IsPositive := recoveryWeight_positive _ hB.le
  have hw (x : Space n) (hx : x ≠ 0) : 0 < ⟪x,W x⟫ := recoveryWeight_definite _ hB.le hx
  have hR : 0 < R := mul_pos hM (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨θ,hθ,maxθ,hp⟩ := pencil_maximum W O hW hw hR ε k
  let fr := canonical_frame _ (pencil_symmetric W O hW R ε θ)
  let U := leadingColumns fr.1 k
  have eqS : S = {x | ⟪x,W x⟫ ≤ R^2} := recoveryEllipsoid_eq_sublevel _ hB.le
  obtain ⟨_,opt,least⟩ := selection_positive W O hW hw hR hε k hθ maxθ fr
  have sl : IsLeast (Set.range (fun V => (score S V)^2)) ((ev θ)⁻¹) := eqS ▸ least
  have eq : (score S U)^2 = (ev θ)⁻¹ := eqS ▸ opt
  have transfer := selection_transfer hA hf r k hδ hM hε.le O U (eq ▸ sl)
  exact ⟨θ,hθ,maxθ,hp,U,eq,sl,transfer⟩

/-- Covariance-model version of all noiseless assertions in Theorem 3.5. -/
theorem covariance_selection_noiseless (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (r k : Fin n) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) (O : Space n →L[ℝ] F) :
    let B := ellipsoidBeta a r δ
    let c := 2+2*B/Real.sqrt 3
    let D := spectralDeficit v a r
    let W := recoveryWeight D B δ
    let R := recoveryRadius B M
    let S := recoveryEllipsoid D B δ M
    let K := covarianceClass A r δ M
    let hB := (ellipsoidBeta_pos a r δ).le
    let cov := noiselessCovariance W O (recoveryWeight_positive D hB)
      (fun _ hx => recoveryWeight_definite D hB hx)
    let score := fun (C : Set (Space n)) (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) =>
      VectorRisk.risk C O U.toContinuousLinearMap.adjoint 0
    ∃ (w : Fin n → Space n) (d : Fin n → ℝ) (hw : AscendingFrame cov w d),
      let U := leadingColumns hw.1 k
      (score S U)^2 = R^2*d k ∧ IsLeast (Set.range (fun V => (score S V)^2)) (R^2*d k) ∧
      score K U ≤ score S U ∧ score S U ≤ c*sInf (Set.range (score K)) := by
  intro B c D W R S K hB cov score
  have hW : W.IsPositive := recoveryWeight_positive D hB
  have hw (x : Space n) (hx : x ≠ 0) : 0 < ⟪x,W x⟫ := recoveryWeight_definite D hB hx
  have hR : 0 < R := mul_pos hM (Real.sqrt_pos.mpr (by positivity))
  have eqS : S = {x | ⟪x,W x⟫ ≤ R^2} := recoveryEllipsoid_eq_sublevel _ hB
  have id := noiselessCovariance_gram W O hW hw
  let J := (Ellipsoid.positiveRoot W hW hw).symm.toContinuousLinearMap
  let Z := J.comp (whitenedKernel W O hW hw)
  change Z.comp Z.adjoint = cov at id
  have hp : cov.IsPositive := id ▸ Z.isPositive_self_comp_adjoint
  let fr := ascending_frame cov hp.isSymmetric
  obtain ⟨opt,least⟩ := selection_noiseless W O hW hw hR k fr
  let d := fun i : Fin n => eigenvalue cov hp.isSymmetric i.rev
  let U := leadingColumns fr.1 k
  have sl : IsLeast (Set.range (fun V => (score S V)^2)) (R^2*d k) := eqS ▸ least
  have eq : (score S U)^2 = R^2*d k := eqS ▸ opt
  have transfer := selection_transfer hA hf r k hδ hM le_rfl O U (eq ▸ sl)
  exact ⟨_,d,fr,eq,sl,transfer⟩

end Paper.Target

