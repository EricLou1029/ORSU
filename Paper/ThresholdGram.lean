import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
/-! Finite real Hilbert factors for the positive Cauchy kernel used on each spectral strip. -/
noncomputable section
namespace Paper.Threshold
open MeasureTheory Matrix Set Real
variable {ι : Type*} [Fintype ι]

/-- Laplace representation of the reciprocal sum is a finite positive
semidefinite Gram matrix for any finite positive spectral parameters. -/
theorem cauchyGram (a : ι → ℝ) (ha : ∀ i, 0<a i) :
    Matrix.PosSemidef (of fun i j => (a i+a j)⁻¹) := by
  classical
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j; simp [add_comm]
  · intro x
    let μ := volume.restrict (Ioi (0:ℝ))
    let f := fun i (t : ℝ) => x i*Real.exp (-a i*t)
    have product (i j : ι) (u : ℝ) : f i u*f j u =
        (x i*x j)*Real.exp ((-(a i+a j))*u) := by
      dsimp [f]; rw [show -(a i+a j)*u= -a i*u+ -a j*u by ring,Real.exp_add]; ring
    have integr (i j : ι) : Integrable (fun t => f i t*f j t) μ := by
      simp_rw [product]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos (ha i) (ha j))) 0).const_mul _
    have term (i j : ι) : ∫ t, f i t*f j t ∂μ = x i*(a i+a j)⁻¹*x j := by
      simp_rw [product]
      rw [integral_const_mul]
      dsimp [μ]; rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos (ha i) (ha j)))]; simp only [mul_zero,Real.exp_zero,neg_div_neg_eq,one_div]; ring
    have h : 0 ≤ ∫ t, (∑ i, f i t)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    have expansion (t) : (∑ i, f i t)^2 = ∑ i, ∑ j, f i t*f j t := by
      rw [sq,Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [expansion] at h
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => integr i j))] at h
    simp_rw [integral_finsetSum _ (fun j _ => integr _ j),term] at h
    simpa only [star_trivial,dotProduct,mulVec,of_apply,Finset.mul_sum,mul_assoc] using h

/-- Euclidean factors with the exact squared row norms 1/(2a). -/
theorem cauchy_factors (a : ι → ℝ) (ha : ∀ i, 0<a i) :
    ∃ (m : ℕ) (u : ι → Fin m → ℝ), (∀ i j, ∑ k, u i k*u j k=(a i+a j)⁻¹) ∧
      ∀ i, ∑ k, (u i k)^2=(2*a i)⁻¹ := by
  obtain ⟨m,w,hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (cauchyGram a ha)
  have he (i j : ι) : ∑ k, w k i*w k j=(a i+a j)⁻¹ := by
    have h := congrArg (fun B : Matrix ι ι ℝ => B i j) hw
    simpa [Matrix.sum_apply,vecMulVec] using h.symm
  exact ⟨m,fun i k => w k i,he,fun i => by simpa [pow_two,two_mul] using he i i⟩
end Paper.Threshold

