import Paper.CauchyRowSelection
import Mathlib.Data.Nat.Log

/-! Effective level count with the manuscript's integer floor convention. -/
noncomputable section
namespace Paper.Threshold
open Sylvester Lorentz ExactLifts

theorem harmonic_dyadic_end (d : ℕ) : harmonicSum (2^d-1)≤(d:ℝ) := by
  induction d with
  | zero => norm_num [harmonicSum]
  | succ d ih =>
    let N := 2^d
    have hn : 0<N := pow_pos (by decide) _
    have hn' : (N:ℝ)≠0 := by exact_mod_cast hn.ne'
    have eq : 2^(d+1)-1=(N-1)+N := by dsimp [N]; rw [pow_succ]; omega
    have b : (∑ i∈Finset.range N, 1/((((N-1)+i:ℕ):ℝ)+1))≤1 := by
      calc _ ≤ ∑ _i∈Finset.range N, 1/(N:ℝ) := by
              apply Finset.sum_le_sum; intro i _
              apply one_div_le_one_div_of_le (by positivity); push_cast
              rw [Nat.cast_sub hn]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
           _ = _ := by simp [hn']
    rw [eq,harmonicSum,Finset.sum_range_add,←harmonicSum]
    change harmonicSum (N-1)+_≤(d+1:ℕ)
    push_cast at b ⊢; exact add_le_add ih b

theorem harmonic_le_log2 (k : ℕ) : harmonicSum k≤1+(Nat.log2 k:ℝ) := by
  have hi := Nat.lt_pow_succ_log_self (b:=2) (by decide) k
  have h := (harmonic_mono (show k≤2^(Nat.log 2 k+1)-1 by omega)).trans (harmonic_dyadic_end _)
  simpa [Nat.log2_eq_log_two,add_comm] using h

theorem dyadic_count {s r : ℕ} (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j)
    (ha : ∀ i,0≤a i) (i₀ : Fin r) (hz : a i₀=0) :
    let k := rowCount (threshold g a)
    ‖schurMultiplier (threshold g a)‖≤1+(Nat.log2 k:ℝ) ∧
    ‖schurMultiplier (cauchy g a)‖≤4+(Nat.log2 k:ℝ) := by
  intro k
  obtain ⟨c⟩ := threshold_codes g a hz
  have b := (nested_upper c).trans ((beta_le_h _).trans (harmonic_le_log2 _))
  exact ⟨b,by linarith [(cauchy_norm_compare g a hg ha).1]⟩

end Paper.Threshold
