import Paper.HarmonicFactor

/-! The decreasing harmonic weights and permutation envelope of Appendix G. -/
noncomputable section
namespace Paper.Lorentz
open Finset
variable {n : ℕ}

def weight (i : ℕ) : ℝ := (Sylvester.harmonicSum (i+1))⁻¹ ^ 2

def phi (z : Fin n → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun σ : Equiv.Perm (Fin n) => ∑ i, weight i.val * z (σ i))

theorem harmonic_mono : Monotone Sylvester.harmonicSum := by
  apply monotone_nat_of_le_succ
  intro i
  simp [Sylvester.harmonicSum,Finset.sum_range_succ]; positivity

theorem harmonic_pos {n : ℕ} (hn : 0<n) : 0<Sylvester.harmonicSum n := by
  have hh : Sylvester.harmonicSum 1=1 := by norm_num [Sylvester.harmonicSum]
  exact hh ▸ zero_lt_one |>.trans_le (harmonic_mono (show 1≤n from hn))

theorem weight_antitone : Antitone weight := by
  intro i j h
  apply pow_le_pow_left₀ (inv_nonneg.mpr (harmonic_pos (Nat.succ_pos j)).le)
  exact inv_anti₀ (harmonic_pos (Nat.succ_pos i)) (harmonic_mono (Nat.succ_le_succ h))

theorem le_phi (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, weight i.val*z (σ i) ≤ phi z := le_sup'
      (fun τ : Equiv.Perm (Fin n) => ∑ i, weight i.val*z (τ i)) (mem_univ σ)

theorem phi_le (z : Fin n → ℝ) {b : ℝ}
    (h : ∀ σ : Equiv.Perm (Fin n), ∑ i, weight i.val*z (σ i) ≤ b) : phi z ≤ b :=
  sup'_le _ _ (fun σ _ => h σ)

end Paper.Lorentz
