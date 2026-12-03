import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp simultaneous and separate spectral tail bounds in Proposition 4.1. -/
noncomputable section
namespace Paper.JointLoss
open Finset Filter
variable {n : ℕ}

def tailSum (z : Fin (n+1) → ℝ) (j : Fin (n+1)) := ∑ i ∈ Ici j, z i ^ 2

private def invG (g : Fin (n+1) → ℝ) : Fin (n+2) → ℝ :=
  Fin.lastCases 0 (fun i => (g i)⁻¹^2)

def profile (g : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  Real.sqrt (invG g i.castSucc-invG g i.succ)

def energy (g : Fin (n+1) → ℝ) := ∑ i, (g i * profile g i)^2

private theorem profile_sq (g : Fin (n+1) → ℝ) (hp : ∀ i, 0 < g i) (hm : Monotone g) (i) :
    profile g i ^ 2 = invG g i.castSucc-invG g i.succ := by
  apply Real.sq_sqrt
  induction i using Fin.lastCases with
  | last => simp [invG,sq_nonneg]
  | cast j =>
    simp only [invG,Fin.lastCases_castSucc,Fin.succ_castSucc]
    apply sub_nonneg.mpr
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hp _).le)
      (inv_anti₀ (hp _) (hm (show j.castSucc ≤ j.succ from Nat.le_succ j.val))) 2

theorem tailSum_profile (g : Fin (n+1) → ℝ) (hp : ∀ i, 0 < g i) (hm : Monotone g) (j) :
    tailSum (profile g) j = (g j)⁻¹^2 := by
  induction j using Fin.reverseInduction with
  | last =>
    have eq : Ici (Fin.last n) = {Fin.last n} := by
      ext i; simp only [mem_Ici,mem_singleton,Fin.ext_iff,Fin.le_iff_val_le_val,Fin.val_last]
      omega
    simp [tailSum,eq,profile_sq g hp hm,invG]
  | cast j ih =>
    have eq : Ici j.castSucc = insert j.castSucc (Ici j.succ) := by
      ext i; simp only [mem_Ici,mem_insert,Fin.le_iff_val_le_val,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]; omega
    have hn : j.castSucc ∉ Ici j.succ := by simp
    rw [tailSum,eq,sum_insert hn,← tailSum,ih,profile_sq g hp hm]
    simp only [invG,Fin.succ_castSucc,Fin.lastCases_castSucc,sub_add_cancel]

theorem energy_eq (g : Fin (n+1) → ℝ) (hp : ∀ i, 0 < g i) (hm : Monotone g) :
    energy g = 1 + ∑ i : Fin n, (1-(g i.castSucc/g i.succ)^2) := by
  unfold energy
  simp only [mul_pow,profile_sq g hp hm]
  rw [Fin.sum_univ_castSucc]
  simp only [invG,Fin.lastCases_castSucc,Fin.succ_castSucc,Fin.succ_last,Fin.lastCases_last,sub_zero]
  have hlast : g (Fin.last n)^2 * (g (Fin.last n))⁻¹^2 = 1 := by field_simp [(hp _).ne']
  rw [hlast,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  field_simp [(hp i.castSucc).ne',(hp i.succ).ne']

theorem energy_pos (g : Fin (n+1) → ℝ) (hp : ∀ i, 0 < g i) (hm : Monotone g) :
    0 < energy g := by
  rw [energy_eq g hp hm]
  apply add_pos_of_pos_of_nonneg zero_lt_one
  apply sum_nonneg
  intro i _
  have q : g i.castSucc/g i.succ ≤ 1 := (div_le_one (hp _)).mpr (hm (show i.castSucc ≤ i.succ from Nat.le_succ i.val))
  have hh := pow_le_pow_left₀ (div_nonneg (hp _).le (hp _).le) q 2
  simpa using sub_nonneg.mpr hh

private def weights (g : Fin (n+1) → ℝ) (j : Fin (n+1)) : ℝ :=
  let f : Fin (n+2) → ℝ := Fin.cases 0 (fun i => g i^2)
  f j.succ - f j.castSucc

private theorem abel (g z : Fin (n+1) → ℝ) :
    (∑ j, weights g j * tailSum z j) = ∑ i, (g i*z i)^2 := by
  classical
  have sumW (i : Fin (n+1)) : ∑ j ∈ Iic i, weights g j = g i^2 := by
    simpa [weights] using Fin.sum_Iic_sub i (Fin.cases (0:ℝ) (fun j => g j^2))
  simp_rw [tailSum,Finset.mul_sum,← Finset.sum_ite_mem_eq (Ici _) _]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mem_Ici]
  calc (∑ j : Fin (n+1), if j ≤ i then weights g j*z i^2 else 0) = (∑ j ∈ Iic i, weights g j)*z i^2 := by
         rw [sum_mul,← sum_ite_mem_eq (Iic i) _]; simp
       _ = _ := by rw [sumW,mul_pow]

theorem weighted_tail_bound (g z : Fin (n+1) → ℝ) (hp : ∀ i, 0 < g i) (hm : Monotone g)
    (b : ℝ) (h : ∀ j, tailSum z j ≤ (b/g j)^2) : ∑ i, (g i*z i)^2 ≤ b^2*energy g := by
  rw [← abel,energy,← abel,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have hw : 0 ≤ weights g j := by
    induction j using Fin.cases with
    | zero => exact sub_nonneg.mpr (sq_nonneg (g 0))
    | succ i =>
      simp only [weights,Fin.cases_succ,Fin.castSucc_succ]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (hp _).le (hm (show i.castSucc ≤ i.succ from Nat.le_succ i.val)) 2)
  rw [tailSum_profile g hp hm]
  calc _ ≤ weights g j*(b/g j)^2 := mul_le_mul_of_nonneg_left (h j) hw
       _ = _ := by ring

theorem geometric_energy (δ : ℝ) (hδ : 0 < δ) :
    energy (fun i : Fin (n+1) => 2^(i.val+1)*δ) = 1 + 3*(n:ℝ)/4 := by
  let g := fun i : Fin (n+1) => (2:ℝ)^(i.val+1)*δ
  have gp (i) : 0 < g i := by dsimp [g]; positivity
  have gm : Monotone g := fun i j hij =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hij _)) hδ.le
  rw [energy_eq g gp gm]
  have ratio (i : Fin n) : g i.castSucc / g i.succ = 1/2 := by
    dsimp [g]; rw [pow_succ (2:ℝ) (i.val+1)]; field_simp
  simp only [ratio,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem geometric_ratio_tendsto : Tendsto (fun n : ℕ => Real.sqrt (1+3*(n:ℝ)/4)) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop ⌈2*max b 0⌉₊] with n hn
  have h := (Nat.le_ceil (2*max b 0)).trans (Nat.cast_le.mpr hn)
  change b ≤ 1+3*(n:ℝ)/4
  linarith [le_max_left b 0,le_max_right b 0]

end Paper.JointLoss
