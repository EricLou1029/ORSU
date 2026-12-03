import Paper.ReportingDecoder
import Paper.TargetSelection

/-! Positive square roots and the zero-noise Moore–Penrose rule in Appendix I. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Ellipsoid Set
open scoped RealInnerProductSpace
attribute [local instance] opMeasurable opBorel
variable {n m p : ℕ}

private theorem positive_square_unique (S B : Endom n) (hs : S.IsPositive) (hb : B.IsPositive)
    (eq : ∀ u, S (S u)=B (B u)) : S=B := by
  let e := hs.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
  let a := hs.isSymmetric.eigenvalues finrank_euclideanSpace_fin
  apply ContinuousLinearMap.coe_injective
  apply e.toBasis.ext; intro i
  have ei : S (e i)=a i • e i := hs.isSymmetric.apply_eigenvectorBasis _ i
  have pos : 0≤a i := hs.toLinearMap.nonneg_eigenvalues _ i
  have square : B (B (e i))=(a i*a i) • e i := by rw [←eq,ei,map_smul,ei,smul_smul]
  change S (e i)=B (e i)
  rw [ei]
  obtain z | ap := pos.eq_or_lt
  · have h := hb.isSymmetric (e i) (B (e i))
    change ⟪B (e i),B (e i)⟫=⟪e i,B (B (e i))⟫ at h
    rw [square,←z] at h
    rw [←z,zero_smul]
    symm; simpa using h
  · let u := B (e i)-a i • e i
    have ker : B u = -(a i) • u := by
      simp only [u,map_sub,map_smul,square,smul_sub,smul_smul,neg_smul,neg_mul]
      abel
    have en := hb.inner_nonneg_right u
    rw [ker,real_inner_smul_right,real_inner_self_eq_norm_sq] at en
    have uz : u=0 := by
      by_contra h; have := mul_neg_of_neg_of_pos (neg_neg_of_pos ap) (sq_pos_of_pos (norm_pos_iff.mpr h)); linarith
    exact (sub_eq_zero.mp uz).symm

theorem measurable_positive_root {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (W : X → Endom n) (cw : Continuous W) (hw : ∀ x, (W x).IsPositive)
    (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫) :
    Measurable fun x => (positiveRoot (W x) (hw x) (pd x)).toContinuousLinearMap := by
  apply measurable_closed_graph
  let S (x : X) := (positiveRoot (W x) (hw x) (pd x)).toContinuousLinearMap
  have eq : {q : X×Endom n | S q.1=q.2}={q | q.2.IsPositive ∧ q.2.comp q.2=W q.1} := by
    ext q
    obtain ⟨h,sq⟩ := positiveRoot_spec (W q.1) (hw q.1) (pd q.1)
    constructor
    · intro e; change S q.1=q.2 at e
      refine ⟨e ▸ h,?_⟩
      ext u : 1; rw [←e]; exact sq u
    · rintro ⟨b,comp⟩
      exact positive_square_unique (S q.1) q.2 h b (fun u => (sq u).trans (congrArg (fun F : Endom n => F u) comp).symm)
  change IsClosed {q : X×Endom n | S q.1=q.2}
  rw [eq]
  exact (positive_operator_closed.preimage continuous_snd).inter
    (isClosed_eq (continuous_compose.comp (continuous_snd.prodMk continuous_snd)) (cw.comp continuous_fst))

private theorem pinv_equiv (S : Space n ≃L[ℝ] Space n) : pinv S.toContinuousLinearMap=S.symm.toContinuousLinearMap := by
  ext u : 1
  apply S.injective
  change S (pinv S.toContinuousLinearMap u)=S (S.symm u)
  rw [S.apply_symm_apply]
  change S.toContinuousLinearMap (pinv S.toContinuousLinearMap u)=u
  rw [apply_pinv]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨S.symm u,S.apply_symm_apply _⟩

theorem measurable_inverse_root {X : Type*} [MeasurableSpace X]
    (W : X → Endom n) (mw : Measurable W) (hw : ∀ x, (W x).IsPositive)
    (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫) :
    Measurable fun x => (positiveRoot (W x) (hw x) (pd x)).symm.toContinuousLinearMap := by
  let S := {A : Endom n // A.IsPositive ∧ ∀ u, u≠0 → 0<⟪u,A u⟫}
  let g (x : X) : S := ⟨W x,hw x,pd x⟩
  have mg : Measurable g := mw.subtype_mk
  simp_rw [←pinv_equiv]
  exact measurable_pinv.comp ((measurable_positive_root (fun A : S => A.val) continuous_subtype_val
    (fun A => A.property.1) (fun A => A.property.2)).comp mg)

theorem measurable_zero_noise_decoder {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (W : X → Endom n) (O : X → Space n →L[ℝ] Space m) (T : X → Space n →L[ℝ] Space p)
    (cw : Continuous W) (mo : Measurable O) (mt : Measurable T)
    (hw : ∀ x, (W x).IsPositive) (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫) :
    Measurable fun x =>
      let J := (positiveRoot (W x) (hw x) (pd x)).symm.toContinuousLinearMap
      ((T x).comp J).comp (pinv ((O x).comp J)) := by
  let S (x) := positiveRoot (W x) (hw x) (pd x)
  have mj : Measurable (fun x => (S x).symm.toContinuousLinearMap) := by
    simp_rw [←pinv_equiv]
    exact measurable_pinv.comp (measurable_positive_root W cw hw pd)
  exact measurable_compose (measurable_compose mt mj) (measurable_pinv.comp (measurable_compose mo mj))
end Paper.Reporting
