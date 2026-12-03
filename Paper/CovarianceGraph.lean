import Paper.GraphRealization
import Paper.Spectrum

/-! Transfer of the graph rotation in Lemma 7.3 to the original spectral state class. -/
noncomputable section
namespace Paper
open Set PaperGeometry ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A spectral head may contain a multiple cutoff eigenvalue. Each input is
allowed to choose its own compatible ordered frame before rotation. -/
theorem covariance_graph_ball {A : Endom n} (hA : A.IsPositive) (k : Fin n)
    (e : Space n ≃ₗᵢ[ℝ] HilbertPair E F) (H : E →L[ℝ] E) (L : F →L[ℝ] F)
    (hdiag : ∀ y, e (A y) = blockDiagonal H L (e y))
    (hhead : ∀ d : E, ∃ w c, OrderedFrame A w c ∧
      e.symm (WithLp.toLp 2 (d,(0:F))) ∈ leadingSpan w k)
    (X : E →L[ℝ] F) {δ M : ℝ} (hres : ‖X.comp H-L.comp X‖ ≤ δ) (d : E)
    (hd : ‖WithLp.toLp 2 (d,X d)‖ ≤ M) :
    e.symm (WithLp.toLp 2 (d,X d)) ∈ covarianceClass A k δ M := by
  let B := blockDiagonal H L
  have sym : B.IsSymmetric := by
    intro x y
    have hx : B x = e (A (e.symm x)) := by simpa [B] using (hdiag (e.symm x)).symm
    have hy : B y = e (A (e.symm y)) := by simpa [B] using (hdiag (e.symm y)).symm
    change ⟪B x,y⟫ = ⟪x,B y⟫
    rw [hx,hy]
    calc ⟪e (A (e.symm x)),y⟫ = ⟪A (e.symm x),e.symm y⟫ := e.inner_map_eq_flip _ _
         _ = ⟪e.symm x,A (e.symm y)⟫ := hA.isSymmetric _ _
         _ = ⟪x,e (A (e.symm y))⟫ := e.symm.inner_map_eq_flip _ _
  have hH : H.IsSymmetric := by
    intro x y
    have h := sym (WithLp.toLp 2 (x,(0:F))) (WithLp.toLp 2 (y,(0:F)))
    change ⟪H x,y⟫ + ⟪L 0,0⟫ = ⟪x,H y⟫+⟪0,L 0⟫ at h
    simpa using h
  have hL : L.IsSymmetric := by
    intro x y
    have h := sym (WithLp.toLp 2 ((0:E),x)) (WithLp.toLp 2 ((0:E),y))
    change ⟪H 0,0⟫ + ⟪L x,y⟫ = ⟪0,H 0⟫ + ⟪x,L y⟫ at h
    simpa using h
  obtain ⟨U,hrange,hcost⟩ := graph_realization H L X hH hL
  let V := (e.trans U).trans e.symm
  let C := V.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hC : C.IsPositive := (ContinuousLinearMap.isPositive_toLinearMap_iff C).mp
    ((LinearMap.isPositive_linearIsometryEquiv_conj_iff V).mpr hA.toLinearMap)
  let D := U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)-B
  have close : ‖C-A‖ ≤ δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hres)
    intro y
    have eq : e ((C-A) y) = D (e y) := by
      change e (V (A (V.symm y)) - A y) = U (B (U.symm (e y))) - B (e y)
      rw [map_sub,hdiag]
      simp [V,B,hdiag]
    calc ‖(C-A) y‖ = ‖D (e y)‖ := by rw [← eq,e.norm_map]
         _ ≤ ‖D‖*‖e y‖ := D.le_opNorm _
         _ ≤ δ*‖y‖ := by rw [e.norm_map]; exact mul_le_mul_of_nonneg_right (hcost.trans hres) (norm_nonneg _)
  have member : WithLp.toLp 2 (d,X d) ∈ range (fun b : E => U (WithLp.toLp 2 (b,(0:F)))) := by
    rw [hrange]; exact mem_range_self d
  obtain ⟨b,hb⟩ := member
  obtain ⟨w,c,hf,hw⟩ := hhead b
  let z := e.symm (WithLp.toLp 2 (b,(0:F)))
  have hz : e.symm (WithLp.toLp 2 (d,X d)) = V z := by simp [V,z,hb]
  refine ⟨by simpa using hd,C,hC,close,(fun i => V (w i)),c,?_,?_⟩
  · refine ⟨(V.toLinearIsometry.orthonormal_comp_iff).mpr hf.1,hf.2.1,fun i => ?_⟩
    change V (A (V.symm (V (w i)))) = _
    rw [V.symm_apply_apply,hf.2.2,map_smul]
  · intro i hi
    rw [hz,V.inner_map_map]
    exact (mem_leadingSpan_iff hf.1 k _).mp hw i hi

end Paper
