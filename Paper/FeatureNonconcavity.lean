import Paper.FeatureFamily
import Paper.SelectionExamples

/-! A segment in the actual normalized feature family where the objective is not concave. -/
noncomputable section
namespace Paper.Target
open ScalarPrice JointOuter Set

def twoFeatureWeights (θ : ℝ) : Fin 2 → ℝ := ![θ,1-θ]

private theorem value (θ : ℝ) : diagEV (twoFeatureWeights θ) 0=max θ (1-θ) := by
  rcases le_total (1-θ) θ with h|h
  · have mon : Antitone (twoFeatureWeights θ ∘ Equiv.refl (Fin 2)) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [twoFeatureWeights]
    simpa [diagEV,twoFeatureWeights,max_eq_left h] using
      eigenvalue_of_frame (coordDiag_symmetric _) (coordinate_order _ _ mon) 0
  · let σ := Equiv.swap (0:Fin 2) 1
    have mon : Antitone (twoFeatureWeights θ ∘ σ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σ,twoFeatureWeights]
    simpa [diagEV,σ,twoFeatureWeights,max_eq_right h] using
      eigenvalue_of_frame (coordDiag_symmetric _) (coordinate_order _ _ mon) 0

theorem feature_nonconcave :
    let D := fun θ => coordDiag (twoFeatureWeights θ)
    (∀ θ∈Icc (0:ℝ) 1, D θ∈featureFamily (ContinuousLinearMap.id ℝ (Space 2))
      (0 : Space 2 →L[ℝ] Space 1) (Icc 0 1) 1 1) ∧
    D (1/2)=(1/2:ℝ) • D 0+(1/2:ℝ) • D 1 ∧
    ¬ConcaveOn ℝ (Icc 0 1) (fun θ => eigenvalue (D θ) (coordDiag_symmetric _) 0) := by
  intro D
  refine ⟨?_,?_,?_⟩
  · intro θ h
    refine ⟨(0,0,twoFeatureWeights θ),⟨le_rfl,le_rfl,?_,?_⟩,?_⟩
    · intro i; fin_cases i <;> simp [twoFeatureWeights] <;> linarith [h.1,h.2]
    · intro b hb
      change 0*1^2+0*1^2+∑ i,twoFeatureWeights θ i*b i≤1
      simp [Fin.sum_univ_two,twoFeatureWeights]
      nlinarith only [mul_le_mul_of_nonneg_left (show b 0≤1 from hb.2 0) h.1,
        mul_le_mul_of_nonneg_left (show b 1≤1 from hb.2 1) (sub_nonneg.mpr h.2)]
    · change (0:ℝ) • ContinuousLinearMap.id ℝ (Space 2) +
        (ContinuousLinearMap.id ℝ (Space 2)).adjoint.comp ((coordDiag (twoFeatureWeights θ)).comp (ContinuousLinearMap.id ℝ _)) +
        (0:ℝ) • _=_
      ext x : 1
      simp [ContinuousLinearMap.adjoint_id,D]
  · ext x i; change (coordDiag (twoFeatureWeights (1/2)) x) i=1/2*(coordDiag (twoFeatureWeights 0) x) i+1/2*(coordDiag (twoFeatureWeights 1) x) i
    simp only [diagonal_coordinate]; fin_cases i <;> norm_num [twoFeatureWeights]
  · intro h
    have bad := h.2 (show (0:ℝ)∈Icc 0 1 by simp) (show (1:ℝ)∈Icc 0 1 by simp)
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
    change 1/2*diagEV (twoFeatureWeights 0) 0+1/2*diagEV (twoFeatureWeights 1) 0≤diagEV (twoFeatureWeights (1/2*0+1/2*1)) 0 at bad
    simp only [value] at bad; norm_num at bad
end Paper.Target
