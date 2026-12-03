import Paper.ReportingDecoder
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Borel Gram–Schmidt orthogonalization of a finite ordered list of
possibly dependent eigenvectors, including zero pivots. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Finset InnerProductSpace
open scoped RealInnerProductSpace
variable {n N : ℕ}

private theorem residual (f : Fin N → Space n) (i : Fin N) :
    gramSchmidt ℝ f i = f i - ∑ j ∈ Iio i,
      (⟪gramSchmidt ℝ f j,f i⟫ / ‖gramSchmidt ℝ f j‖^2) • gramSchmidt ℝ f j := by
  have h := gramSchmidt_def'' ℝ f i
  exact eq_sub_of_add_eq h.symm

theorem measurable_gramSchmidt {X : Type*} [MeasurableSpace X] (f : X → Fin N → Space n)
    (mf : ∀ i, Measurable (fun x => f x i)) (i : Fin N) :
    Measurable fun x => gramSchmidt ℝ (f x) i := by
  apply wellFounded_lt.induction i
  intro i ih
  simp_rw [residual (i:=i)]
  apply (mf i).sub
  apply Finset.measurable_sum; intro j hj
  have m := ih j (Finset.mem_Iio.mp hj)
  exact ((m.inner (𝕜:=ℝ) (mf i)).div ((continuous_norm.measurable.comp m).pow_const 2)).smul m

theorem measurable_normalized_gramSchmidt {X : Type*} [MeasurableSpace X] (f : X → Fin N → Space n)
    (mf : ∀ i, Measurable (fun x => f x i)) (i : Fin N) :
    Measurable fun x => gramSchmidtNormed ℝ (f x) i := by
  have m := measurable_gramSchmidt f mf i
  exact (continuous_norm.measurable.comp m).inv.smul m

theorem gramSchmidt_eigen (A : Endom n) (sym : A.IsSymmetric) (a : Fin N → ℝ)
    (f : Fin N → Space n) (hf : ∀ i, A (f i)=a i • f i) (i : Fin N) :
    A (gramSchmidtNormed ℝ f i)=a i • gramSchmidtNormed ℝ f i := by
  have aux (k : Fin N) : A (gramSchmidt ℝ f k)=a k • gramSchmidt ℝ f k := by
    apply wellFounded_lt.induction k
    intro k ih
    rw [residual f k,map_sub,map_sum,smul_sub,Finset.smul_sum,hf]
    congr 1; apply Finset.sum_congr rfl
    intro j hj
    have ej := ih j (Finset.mem_Iio.mp hj)
    by_cases eq : a j=a k
    · rw [map_smul,ej,eq,smul_comm]
    · have ss := sym (gramSchmidt ℝ f j) (f k)
      change ⟪A _,_⟫=⟪_,A _⟫ at ss
      rw [ej,hf,real_inner_smul_left,real_inner_smul_right] at ss
      have z : ⟪gramSchmidt ℝ f j,f k⟫=0 := by
        apply (mul_eq_zero.mp (show (a j-a k)*⟪gramSchmidt ℝ f j,f k⟫=0 by linarith)).resolve_left (sub_ne_zero.mpr eq)
      simp [z]
  rw [gramSchmidtNormed,map_smul,aux,smul_comm]
end Paper.Reporting
