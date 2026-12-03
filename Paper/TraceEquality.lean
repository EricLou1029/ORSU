import Paper.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-! The equality case of the finite ordered trace variational principle. -/
noncomputable section
namespace Paper.TraceCutoff
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ}

private def selection (k i : Fin n) : ℝ := if i≤k then 1 else 0

private theorem selection_sum (k : Fin n) :
    ∑ i : Fin n,selection k i=(k.val+1:ℕ) := by
  have eq : Finset.univ.filter (fun i : Fin n => i≤k)=Finset.Iic k := by ext i; simp
  simp [selection,Finset.sum_boole,eq]

private theorem prefix_selection (k : Fin n) (a : Fin n → ℝ) :
    (∑ i,a i*selection k i)=∑ i∈Finset.Iic k,a i := by
  have eq : Finset.univ.filter (fun i : Fin n => i≤k)=Finset.Iic k := by ext i; simp
  simp [selection,mul_ite,←Finset.sum_filter,eq]

theorem equality_case (k : Fin n) (a t : Fin n → ℝ) (anti : Antitone a)
    (unit : ∀ i,t i∈Icc 0 1) (mass : (∑ i,t i)=(k.val+1:ℕ)) :
    (∑ i,a i*t i)≤∑ i∈Finset.Iic k,a i ∧
    ((∑ i,a i*t i)=∑ i∈Finset.Iic k,a i ↔
      (∀ i,a k<a i → t i=1) ∧ ∀ i,a i<a k → t i=0) := by
  let loss (i : Fin n) := (a i-a k)*(selection k i-t i)
  have nonneg (i : Fin n) : 0≤loss i := by
    by_cases h : i≤k
    · exact mul_nonneg (sub_nonneg.mpr (anti h)) (by simpa [selection,h] using (unit i).2)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (anti (le_of_not_ge h))) (by simpa [selection,h] using (unit i).1)
  have eq : (∑ i,loss i)=(∑ i∈Finset.Iic k,a i)-∑ i,a i*t i := by
    rw [←prefix_selection]
    calc _ = ∑ i,(a i*selection k i-a i*t i-(a k*selection k i-a k*t i)) := by
           apply Finset.sum_congr rfl; intro i _; dsimp [loss]; ring
         _ = _ := by simp only [Finset.sum_sub_distrib,←Finset.mul_sum,selection_sum,mass,sub_self,sub_zero]
  have pos := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => nonneg i)
  refine ⟨by linarith,?_⟩
  constructor
  · intro same
    have zero : ∀ i,loss i=0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp (by linarith [eq,same] : (∑ i,loss i)=0) i (Finset.mem_univ _)
    constructor
    · intro i hi
      have loc : i≤k := le_of_not_gt (fun h => hi.not_ge (anti h.le))
      have h := (mul_eq_zero.mp (zero i)).resolve_left (sub_ne_zero.mpr hi.ne')
      exact (sub_eq_zero.mp (by simpa only [selection,if_pos loc] using h : 1-t i=0)).symm
    · intro i hi
      have loc : ¬i≤k := fun h => hi.not_ge (anti h)
      have h := (mul_eq_zero.mp (zero i)).resolve_left (sub_ne_zero.mpr hi.ne)
      simpa [selection,loc] using h
  · rintro ⟨top,bot⟩
    have zero (i : Fin n) : loss i=0 := by
      dsimp [loss]; rcases lt_trichotomy (a i) (a k) with lo|same|hi
      · simp [selection,show ¬i≤k from fun h => lo.not_ge (anti h),bot i lo]
      · simp [same]
      · simp [selection,le_of_not_gt (fun (h : k < i) => hi.not_ge (anti h.le)),top i hi]
    simp only [zero,Finset.sum_const_zero] at eq
    linarith
end Paper.TraceCutoff
