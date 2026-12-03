import Paper.CodimensionResidual

/-! Minkowski's inequality for the quotient-coordinate correction. -/
noncomputable section
namespace Paper.Codimension
open MeasureTheory Set ScalarPrice Target
variable {Ω G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup G] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem correction_lpNorm {d : ℕ} (f : Ω → G) (h : Fin d → Ω → ℝ) (r : Ω → G)
    {a c ζ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hh : ∀ i, MemLp (h i) 2 μ) (hr : MemLp r 2 μ)
    (bd : ∀ x, ‖f x‖ ≤ c+a*(∑ i, |h i x|)+‖r x‖) (ub : ∀ i, lpNorm (h i) 2 μ ≤ ζ) :
    lpNorm f 2 μ ≤ c+a*((d:ℝ)*ζ)+lpNorm r 2 μ := by
  let s := ∑ i, (fun x => |h i x|)
  have hs : MemLp s 2 μ := memLp_finsetSum' _ (fun i _ => (hh i).norm)
  have bs : lpNorm s 2 μ ≤ d*ζ := by
    apply (lpNorm_sum_le (fun i _ => (hh i).norm) (by norm_num)).trans
    calc
      ∑ i, lpNorm (fun x => |h i x|) 2 μ ≤ ∑ _i : Fin d,ζ := Finset.sum_le_sum (fun i _ => by
        rw [lpNorm_fun_abs (hh i).aestronglyMeasurable]; exact ub i)
      _ = _ := by simp
  let u := (fun _ : Ω => c) + a • s
  have hu : MemLp u 2 μ := (memLp_const c).add (hs.const_smul a)
  have base : lpNorm (fun _ : Ω => c) 2 μ = c := by
    simp [lpNorm_const',Real.norm_eq_abs,abs_of_nonneg hc]
  have scale : lpNorm (a • s) 2 μ = a*lpNorm s 2 μ := by
    rw [lpNorm_const_smul]
    simp [Real.norm_eq_abs,abs_of_nonneg ha]
  have bu : lpNorm u 2 μ ≤ c+a*((d:ℝ)*ζ) := by
    apply (lpNorm_add_le (memLp_const c) (by norm_num)).trans
    rw [base,scale]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left bs ha)
  let g := u+(fun x => ‖r x‖)
  have gmem : MemLp g 2 μ := hu.add hr.norm
  apply (lpNorm_mono_real gmem (fun x => by simpa [g,u,s,Finset.sum_apply] using bd x)).trans
  apply (lpNorm_add_le hu (by norm_num)).trans
  rw [lpNorm_norm hr.aestronglyMeasurable]
  exact add_le_add bu le_rfl
end Paper.Codimension
