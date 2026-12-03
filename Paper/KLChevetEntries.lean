import Paper.KLChevetConditional
import Paper.KLChevetRadius
import Paper.KLCovarianceDecoupling
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Finite tests for the decoupled sample, in the maximum absolute entry norm. -/

noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Matrix Paper.KLChevet
open scoped BigOperators
attribute [local instance 2000] dualTopology operatorTopology
variable {m n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A matrix of linear tests on operators, with the maximum absolute entry norm. -/
def entries (u : Fin m → StrongDual ℝ E) :
    (StrongDual ℝ E →L[ℝ] E) →L[ℝ] (Fin m → Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (u j).comp (ContinuousLinearMap.apply ℝ E (u i))

@[simp] theorem entries_apply (u : Fin m → StrongDual ℝ E) (A : StrongDual ℝ E →L[ℝ] E)
    (i j : Fin m) : entries u A i j = u j (A (u i)) := rfl

abbrev pairedSize (m : ℕ) := 2 * (m*m)

private def key (m : ℕ) : Fin (pairedSize m) ≃ Fin 2 × (Fin m × Fin m) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm)

def signedTest (u : Fin m → StrongDual ℝ E) (j : Fin (pairedSize m)) : StrongDual ℝ E :=
  if ((key m) j).1 = 0 then u ((key m) j).2.1 else -u ((key m) j).2.1

def secondTest (u : Fin m → StrongDual ℝ E) (j : Fin (pairedSize m)) : StrongDual ℝ E :=
  u ((key m) j).2.2

theorem signedTest_unit (u : Fin m → StrongDual ℝ E) (unit : ∀ i, ‖u i‖ ≤ 1)
    (j : Fin (pairedSize m)) : ‖signedTest u j‖ ≤ 1 := by
  unfold signedTest
  split <;> simpa using unit _

def rawCross (u : Fin m → StrongDual ℝ E) (x y : Fin n → E) (i j : Fin m) : ℝ :=
  ∑ k, u i (x k) * u j (y k)

theorem entries_cross (u : Fin m → StrongDual ℝ E) (x y : Fin n → E) :
    entries u (cross x y) = (n : ℝ)⁻¹ • rawCross u x y := by
  ext i j
  simp [entries_apply, cross, rawCross, mixed]

private theorem ent_abs_le (Q : Fin m → Fin m → ℝ) (i j : Fin m) : |Q i j| ≤ ‖Q‖ :=
  (norm_le_pi_norm (Q i) j).trans (norm_le_pi_norm Q i)

private theorem signed_sup (hm : 0 < m) (Q : Fin m → Fin m → ℝ) :
    ‖Q‖ = ⨆ l : Fin (pairedSize m),
      if ((key m) l).1 = 0 then Q ((key m) l).2.1 ((key m) l).2.2
      else - Q ((key m) l).2.1 ((key m) l).2.2 := by
  have : NeZero (pairedSize m) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.mul_pos hm hm))⟩
  let f (l : Fin (pairedSize m)) := if ((key m) l).1 = 0 then Q ((key m) l).2.1 ((key m) l).2.2
    else -Q ((key m) l).2.1 ((key m) l).2.2
  change ‖Q‖ = ⨆ l, f l
  have bound (i j : Fin m) : |Q i j| ≤ ⨆ l, f l := by
    have p := le_ciSup (Finite.bddAbove_range f) ((key m).symm (0,(i,j)))
    have q := le_ciSup (Finite.bddAbove_range f) ((key m).symm (1,(i,j)))
    simp only [f, Equiv.apply_symm_apply, if_true] at p
    simp [f] at q
    exact abs_le.mpr ⟨by linarith, p⟩
  have nonneg := (abs_nonneg _).trans (bound ⟨0,hm⟩ ⟨0,hm⟩)
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg nonneg).mpr fun i =>
      (pi_norm_le_iff_of_nonneg nonneg).mpr fun j => bound i j
  · apply ciSup_le
    intro l
    unfold f
    split
    · exact (le_abs_self _).trans (ent_abs_le _ _ _)
    · exact (neg_le_abs _).trans (ent_abs_le _ _ _)

theorem rawCross_signed (hm : 0 < m) (u : Fin m → StrongDual ℝ E) (x y : Fin n → E) :
    ‖rawCross u x y‖ = ⨆ l : Fin (pairedSize m),
        ∑ i, secondTest u l (y i) * signedTest u l (x i) := by
  rw [signed_sup hm]
  apply congrArg iSup
  funext l
  simp only [signedTest, secondTest, rawCross]
  split <;> simp [mul_comm, Finset.sum_neg_distrib]

/-- The radius of every empirical coefficient row is controlled using only
the diagonal of the same finite test matrix. -/
theorem finite_empirical_radius (hn : 0 < n) (u : Fin m → StrongDual ℝ E)
    (unit : ∀ i, ‖u i‖ ≤ 1) (y : Fin n → E) (C : StrongDual ℝ E →L[ℝ] E) (j : Fin m) :
    (∑ k, u j (y k) ^ 2) ≤
      Real.sqrt ((n:ℝ) * (‖entries u (empirical y - C)‖ + ‖C‖)) ^ 2 := by
  have hdiag := ent_abs_le (entries u (empirical y - C)) j j
  have hC : u j (C (u j)) ≤ ‖C‖ := by
    have a := (u j).le_opNorm (C (u j))
    have b := C.le_opNorm (u j)
    have c := mul_le_mul_of_nonneg_right (unit j) (norm_nonneg (C (u j)))
    have d := mul_le_mul_of_nonneg_left (unit j) (norm_nonneg C)
    linarith [le_abs_self (u j (C (u j))), Real.norm_eq_abs (u j (C (u j)))]
  have ent : entries u (empirical y - C) j j = (n:ℝ)⁻¹ * ∑ k, (u j (y k))^2 - u j (C (u j)) := by
    simp [empirical_apply, pow_two]
  rw [ent] at hdiag
  have e : (n:ℝ)⁻¹ * ∑ k, (u j (y k))^2 ≤ ‖entries u (empirical y-C)‖ + ‖C‖ := by
    linarith [(abs_le.mp hdiag).2]
  rw [Real.sq_sqrt (by positivity)]
  have d := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n)
  simpa [←mul_assoc, Nat.ne_of_gt hn] using d

theorem secondTest_mem (u : Fin m → StrongDual ℝ E) (j : Fin (pairedSize m)) :
    ∃ i : Fin m, secondTest u j = u i := ⟨_, rfl⟩

end Paper.KLCovariance
