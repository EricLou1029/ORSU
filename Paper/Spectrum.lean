import Paper.Model
import Mathlib.Order.Interval.Finset.Fin

/-! Spectral comparison in the actual frame witnesses, including repeated eigenvalues. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A C : Endom n} {v w : Fin n → Space n} {a c : Fin n → ℝ}

def frameBasis (hv : Orthonormal ℝ v) : OrthonormalBasis (Fin n) ℝ (Space n) :=
  OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [Space])).ge

@[simp] theorem frameBasis_apply (hv : Orthonormal ℝ v) (i : Fin n) :
    frameBasis hv i = v i := by
  exact congrFun (OrthonormalBasis.coe_mk _ _) i

def leadingSpan (v : Fin n → Space n) (k : Fin n) : Submodule ℝ (Space n) :=
  Submodule.span ℝ (v '' Iic k)

theorem mem_leadingSpan_iff (hv : Orthonormal ℝ v) (k : Fin n) (x : Space n) :
    x ∈ leadingSpan v k ↔ ∀ i, k < i → ⟪v i,x⟫ = 0 := by
  classical
  constructor
  · intro hx i hi
    have inc : leadingSpan v k ≤ LinearMap.ker (innerSL ℝ (v i)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change ⟪v i,v j⟫ = 0
      rw [orthonormal_iff_ite.mp hv, if_neg (ne_of_gt (lt_of_le_of_lt hj hi))]
    exact inc hx
  · intro hx
    have hexp : ∑ i, ⟪v i,x⟫ • v i = x := by simpa using (frameBasis hv).sum_repr' x
    rw [← hexp]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ≤ k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    · simp [hx i (lt_of_not_ge hi)]

theorem frame_rayleigh (hf : OrderedFrame A v a) (x : Space n) :
    ⟪x,A x⟫ = ∑ i, a i * ⟪v i,x⟫ ^ 2 := by
  have hexp : ∑ i, ⟪v i,x⟫ • v i = x := by simpa using (frameBasis hf.1).sum_repr' x
  nth_rw 2 [← hexp]
  simp only [map_sum, map_smul, hf.2.2, inner_sum, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x (v i)]
  ring

theorem frame_parseval (hv : Orthonormal ℝ v) (x : Space n) :
    ∑ i, ⟪v i,x⟫ ^ 2 = ‖x‖ ^ 2 := by
  simpa using (frameBasis hv).sum_sq_inner_right x

/-- The leading span meets the orthogonal complement of any family of `k.val` vectors. -/
theorem common_vector (hv : Orthonormal ℝ v) (w : Fin n → Space n) (k : Fin n) :
    ∃ x : Space n, x ≠ 0 ∧ x ∈ leadingSpan v k ∧ ∀ j < k, ⟪w j,x⟫ = 0 := by
  classical
  let U := leadingSpan v k
  let f : U →ₗ[ℝ] (Iio k → ℝ) :=
    LinearMap.pi fun j => (innerSL ℝ (w j.val)).toLinearMap.comp U.subtype
  have hu : Module.finrank ℝ U = k.val + 1 := by
    have h := finrank_span_eq_card (hv.linearIndependent.comp
      (Subtype.val : Iic k → Fin n) Subtype.val_injective)
    calc Module.finrank ℝ U = Fintype.card (Iic k) := by
           change Module.finrank ℝ ↥(Submodule.span ℝ (v '' Iic k)) = _
           rw [Set.image_eq_range]
           exact h
         _ = _ := by
           rw [← Nat.card_eq_fintype_card, ← Finset.coe_Iic]
           change Nat.card ↥(Finset.Iic k) = _
           rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fin.card_Iic]
  have hl : Module.finrank ℝ (Iio k → ℝ) < Module.finrank ℝ U := by
    rw [hu]
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, ← Finset.coe_Iio]
    change Nat.card ↥(Finset.Iio k) < _
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fin.card_Iio]
    exact Nat.lt_succ_self _
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hl)
  refine ⟨z,fun h => hz0 (Subtype.ext h), z.property,fun j hj => ?_⟩
  exact congrFun (show f z = 0 from hz) ⟨j,hj⟩

/-- Weyl's perturbation bound for any ordered orthonormal eigenframes. -/
theorem orderedFrame_weyl (hA : OrderedFrame A v a) (hC : OrderedFrame C w c) (k : Fin n) :
    |a k - c k| ≤ ‖A-C‖ := by
  suffices one : ∀ {P Q : Endom n} {b d : Fin n → ℝ} {u z : Fin n → Space n},
      OrderedFrame P u b → OrderedFrame Q z d → b k - d k ≤ ‖P-Q‖ by
    exact abs_sub_le_iff.mpr ⟨one hA hC, by simpa [norm_sub_rev C A] using one hC hA⟩
  intro P Q b d u z hP hQ
  obtain ⟨x,hx,hU,hZ⟩ := common_vector hP.1 z k
  have hh := (mem_leadingSpan_iff hP.1 k x).mp hU
  have lower : b k * ‖x‖^2 ≤ ⟪x,P x⟫ := by
    rw [← frame_parseval hP.1 x, Finset.mul_sum, frame_rayleigh hP]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hP.2.1 h) (sq_nonneg _)
    · simp [hh i (lt_of_not_ge h)]
  have upper : ⟪x,Q x⟫ ≤ d k * ‖x‖^2 := by
    rw [← frame_parseval hQ.1 x, Finset.mul_sum, frame_rayleigh hQ]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : k ≤ i
    · exact mul_le_mul_of_nonneg_right (hQ.2.1 h) (sq_nonneg _)
    · simp [hZ i (lt_of_not_ge h)]
  have diff : ⟪x,P x⟫ - ⟪x,Q x⟫ ≤ ‖P-Q‖ * ‖x‖ ^ 2 := by
    rw [← inner_sub_right]
    calc ⟪x,(P-Q) x⟫ ≤ ‖x‖ * ‖(P-Q) x‖ := real_inner_le_norm _ _
         _ ≤ ‖x‖ * (‖P-Q‖ * ‖x‖) :=
             mul_le_mul_of_nonneg_left ((P-Q).le_opNorm x) (norm_nonneg _)
         _ = _ := by ring
  apply le_of_mul_le_mul_right (a := ‖x‖^2) _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
  linarith only [lower,upper,diff]

/-- The lower Rayleigh quotient in the proof of the spectral plateau inclusion. -/
theorem covariance_rayleigh_lower (hA : OrderedFrame A v a) {k : Fin n} {δ M : ℝ}
    {x : Space n} (hx : x ∈ covarianceClass A k δ M) :
    (a k - 2*δ) * ‖x‖^2 ≤ ⟪x,A x⟫ := by
  obtain ⟨_,C,_,hd,w,c,hC,ht⟩ := hx
  have lower : c k * ‖x‖^2 ≤ ⟪x,C x⟫ := by
    rw [← frame_parseval hC.1 x, Finset.mul_sum, frame_rayleigh hC]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hC.2.1 h) (sq_nonneg _)
    · simp [ht i (lt_of_not_ge h)]
  have hw := (le_abs_self (a k-c k)).trans (orderedFrame_weyl hA hC k)
  rw [norm_sub_rev A C] at hw
  have dif : ⟪x,C x⟫ - ⟪x,A x⟫ ≤ δ * ‖x‖^2 := by
    rw [← inner_sub_right]
    calc ⟪x,(C-A) x⟫ ≤ ‖x‖ * ‖(C-A) x‖ := real_inner_le_norm _ _
         _ ≤ ‖x‖ * (δ * ‖x‖) := by gcongr; exact ((C-A).le_opNorm x).trans (by gcongr)
         _ = _ := by ring
  nlinarith only [lower,dif,mul_le_mul_of_nonneg_right (hw.trans hd) (sq_nonneg ‖x‖)]

/-- The intersection of the state class with the deep tail contains only zero,
the nontrivial direction of the second assertion of (3.2). -/
theorem covariance_deep_tail_eq_zero (hA : OrderedFrame A v a) {k : Fin n} {δ M : ℝ}
    {x : Space n} (hx : x ∈ covarianceClass A k δ M)
    (ht : ∀ i, a k - 2*δ ≤ a i → ⟪v i,x⟫ = 0) : x = 0 := by
  classical
  by_contra hn
  have nz : ∃ i, ⟪v i,x⟫ ≠ 0 := by
    by_contra! h
    have hsum := frame_parseval hA.1 x
    simp [h] at hsum
    exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne hsum
  obtain ⟨j,hj⟩ := nz
  have gt : a j < a k - 2*δ := lt_of_not_ge (fun h => hj (ht j h))
  have lower := covariance_rayleigh_lower hA hx
  rw [frame_rayleigh hA, ← frame_parseval hA.1 x, Finset.mul_sum] at lower
  apply (not_lt_of_ge lower)
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : a i ≤ a k - 2*δ
    · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    · simp [ht i (le_of_not_ge h)]
  · exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_right gt (sq_pos_of_ne_zero hj)⟩

/-- The first assertion of J.1, valid for any two ordered indices. -/
theorem perturbed_spectral_gap (hA : OrderedFrame A v a) (hC : OrderedFrame C w c)
    (i j : Fin n) {δ : ℝ} (hd : ‖C-A‖ ≤ δ) :
    a i-a j-2*δ ≤ c i-c j := by
  have hi := (abs_le.mp ((orderedFrame_weyl hC hA i).trans hd)).1
  have hj := (abs_le.mp ((orderedFrame_weyl hC hA j).trans hd)).2
  linarith

end Paper
