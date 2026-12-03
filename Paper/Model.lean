import ScalarPrice.Prices
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Section 2. The index `k : Fin n` is the zero-based cutoff, so the retained rank is
`k.val + 1`. All ordered orthonormal eigenframes of each admissible covariance are allowed. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace

abbrev Endom (n : ℕ) := Space n →L[ℝ] Space n

/-- A full ordered eigenframe. Repeated eigenvalues impose no basis tie-break. -/
def OrderedFrame {n : ℕ} (C : Endom n) (v : Fin n → Space n) (a : Fin n → ℝ) : Prop :=
  Orthonormal ℝ v ∧ Antitone a ∧ ∀ i, C (v i) = a i • v i

/-- The norm-bounded union of all admissible leading subspace balls, equation (2.1). -/
def covarianceClass {n : ℕ} (A : Endom n) (k : Fin n) (δ M : ℝ) : Set (Space n) :=
  {x | ‖x‖ ≤ M ∧ ∃ C : Endom n, C.IsPositive ∧ ‖C - A‖ ≤ δ ∧
    ∃ (v : Fin n → Space n) (a : Fin n → ℝ), OrderedFrame C v a ∧
      ∀ i, k < i → ⟪v i, x⟫ = 0}

variable {n : ℕ} {A : Endom n} {k : Fin n} {δ M : ℝ}

theorem zero_mem_covarianceClass (hA : A.IsPositive) (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    0 ∈ covarianceClass A k δ M := by
  have hS := hA.toLinearMap.isSymmetric
  have hd : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  refine ⟨by simpa using hM, A, hA, by simpa using hδ, hS.eigenvectorBasis hd,
    hS.eigenvalues hd, ⟨(hS.eigenvectorBasis hd).orthonormal,
    hS.eigenvalues_antitone hd, ?_⟩, by simp⟩
  exact hS.apply_eigenvectorBasis hd

theorem covarianceClass_neg {x : Space n} (hx : x ∈ covarianceClass A k δ M) :
    -x ∈ covarianceClass A k δ M := by
  obtain ⟨hm,C,hC,hd,v,a,hf,hx⟩ := hx
  exact ⟨by simpa using hm, C,hC,hd,v,a,hf, fun i hi => by simp [hx i hi]⟩

theorem covarianceClass_boundary_nonempty (hA : A.IsPositive) (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    ∃ x ∈ covarianceClass A k δ M, ‖x‖ = M := by
  have hS := hA.toLinearMap.isSymmetric
  have hd : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  let v := hS.eigenvectorBasis hd
  have hm : ‖M • v k‖ = M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM, v.orthonormal.norm_eq_one, mul_one]
  refine ⟨M • v k, ⟨hm.le, A, hA, by simpa using hδ, v, hS.eigenvalues hd,
    ⟨v.orthonormal, hS.eigenvalues_antitone hd, hS.apply_eigenvectorBasis hd⟩,
    fun i hi => ?_⟩, hm⟩
  rw [real_inner_smul_right, orthonormal_iff_ite.mp v.orthonormal, if_neg (ne_of_gt hi), mul_zero]

theorem covarianceClass_star : StarConvex ℝ 0 (covarianceClass A k δ M) := by
  rintro x ⟨hm,C,hC,hd,v,e,hf,hx⟩ a b ha hb hab
  simp only [smul_zero, zero_add]
  refine ⟨?_, C,hC,hd,v,e,hf, fun i hi => by simp [real_inner_smul_right, hx i hi]⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact (mul_le_of_le_one_left (norm_nonneg x) (by linarith)).trans hm

private abbrev Witness (n : ℕ) := Endom n × (Fin n → Space n) × (Fin n → ℝ) × Space n

private def closedConditions (n : ℕ) (k : Fin n) : Set (Witness n) :=
  {p | p.1.IsPositive ∧ OrderedFrame p.1 p.2.1 p.2.2.1 ∧
    ∀ i, k < i → ⟪p.2.1 i, p.2.2.2⟫ = 0}

private theorem closed_forall {X : Type*} {I : Sort*} [TopologicalSpace X] {p : X → I → Prop}
    (hp : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  first
  | simpa only [ofPred_forall] using isClosed_iInter hp
  | simpa only [setOf_forall] using isClosed_iInter hp

private theorem conditions_closed : IsClosed (closedConditions n k) := by
  simp only [closedConditions, OrderedFrame, ContinuousLinearMap.isPositive_iff,
    LinearMap.IsSymmetric, orthonormal_iff_ite, Antitone]
  repeat' first | apply IsClosed.inter | refine closed_forall fun _ => ?_
  all_goals first | solve | apply isClosed_eq <;> fun_prop | apply isClosed_le <;> fun_prop
                  | skip
  rename_i x y
  change IsClosed {p : Witness n | ⟪p.1 x,y⟫ = ⟪x,p.1 y⟫}
  apply isClosed_eq <;> fun_prop

/-- Compactness includes covariances with a tie at the cutoff. -/
theorem covarianceClass_compact : IsCompact (covarianceClass A k δ M) := by
  let box : Set (Witness n) := Metric.closedBall A δ ×ˢ
    (univ.pi (fun _ : Fin n => Metric.sphere (0 : Space n) 1) ×ˢ
    (univ.pi (fun _ : Fin n => Set.Icc (-(‖A‖+δ)) (‖A‖+δ)) ×ˢ
    Metric.closedBall (0 : Space n) M))
  have hc : IsCompact box :=
    (isCompact_closedBall _ _).prod ((isCompact_univ_pi fun _ => isCompact_sphere _ _).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_closedBall _ _)))
  have heq : covarianceClass A k δ M =
      (fun p : Witness n => p.2.2.2) '' (box ∩ closedConditions n k) := by
    ext x
    constructor
    · rintro ⟨hx,C,hC,hd,v,a,hf,ht⟩
      have hn (i : Fin n) := hf.1.norm_eq_one i
      have hc' : ‖C‖ ≤ ‖A‖ + δ := by
        calc ‖C‖ = ‖(C-A)+A‖ := by rw [sub_add_cancel]
             _ ≤ ‖C-A‖ + ‖A‖ := norm_add_le _ _
             _ ≤ _ := by linarith
      have ha (i : Fin n) : |a i| ≤ ‖A‖ + δ := by
        have h := C.le_opNorm (v i)
        rw [hf.2.2 i, norm_smul, hn i, mul_one, mul_one, Real.norm_eq_abs] at h
        exact h.trans hc'
      refine ⟨(C,v,a,x), ⟨⟨?_,⟨?_,⟨?_,?_⟩⟩⟩,hC,hf,ht⟩,rfl⟩
      · exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hd)
      · exact fun i _ => Metric.mem_sphere.mpr (by simpa using hn i)
      · exact fun i _ => abs_le.mp (ha i)
      · exact Metric.mem_closedBall.mpr (by simpa using hx)
    · rintro ⟨⟨C,v,a,x⟩, ⟨⟨hd,_,_,hm⟩,hC,hf,ht⟩,rfl⟩
      exact ⟨by simpa [Metric.mem_closedBall] using hm, C,hC,
        by simpa [Metric.mem_closedBall, dist_eq_norm] using hd,v,a,hf,ht⟩
  rw [heq]
  exact (hc.inter_right conditions_closed).image (by fun_prop)

end Paper
