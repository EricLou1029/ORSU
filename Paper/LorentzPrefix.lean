import Paper.LorentzWeights
import Paper.LorentzEnvelope
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort

/-! The firstCoords estimate for the harmonic-weight permutation envelope. -/
noncomputable section
namespace Paper.Lorentz
open Finset Paper.Sylvester
variable {n : ℕ}

def W (t : Fin n) := ∑ i : Fin n, if i≤t then weight i.val else 0
def firstCoords (t : Fin n) (z : Fin n → ℝ) (i : Fin n) := if i≤t then z i else 0

theorem weight_pos (i : ℕ) : 0<weight i := sq_pos_of_pos (inv_pos.mpr (harmonic_pos (Nat.succ_pos i)))

theorem sum_prefix (t : Fin n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (if i≤t then f i.val else 0) = ∑ i∈range (t.val+1), f i := by
  have eq : (fun i : Fin n => if i≤t then f i.val else 0) = fun i => if i.val<t.val+1 then f i.val else 0 := by
    funext i; simp only [Nat.lt_succ_iff]; rfl
  rw [eq,Fin.sum_univ_eq_sum_range (fun i => if i<t.val+1 then f i else 0)]
  simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero]
  congr 1; ext i; simp only [mem_filter,mem_range]; omega

theorem weight_W (t : Fin n) : ((t.val:ℝ)+1)*weight t.val ≤ W t := by
  rw [W,sum_prefix]
  calc _ = ∑ _∈range (t.val+1), weight t.val := by simp
       _ ≤ _ := sum_le_sum (fun j hj => weight_antitone (by have := mem_range.mp hj; omega))

theorem W_nonneg (t : Fin n) : 0≤W t :=
  (mul_nonneg (by positivity) (weight_pos t.val).le).trans (weight_W t)

theorem phi_nonneg {z : Fin n → ℝ} (hz : ∀ i, 0≤z i) : 0≤phi z :=
  (Finset.sum_nonneg (fun i _ => mul_nonneg (weight_pos i.val).le (hz i))).trans (le_phi z (Equiv.refl _))

theorem phi_prefix {t : Fin n} (z : Fin n → ℝ) :
    phi (firstCoords t z) ≤ Real.sqrt (65*((t.val:ℝ)+1))*weight t.val *
       Real.sqrt (∑ j, if j≤t then (z j)^2 else 0) := by
  let A : Fin n → ℝ := fun i => (weight i.val)^2
  let B : Fin n → ℝ := fun i => if i≤t then 1 else 0
  have hmA : Antitone A := fun i j hij => pow_le_pow_left₀ (weight_pos _).le (weight_antitone hij) _
  have hmB : Antitone B := by intro i j hij; dsimp [B]; split_ifs <;> norm_num; omega
  have bound (σ : Equiv.Perm (Fin n)) : ∑ i, (if σ i≤t then weight i.val else 0)^2 ≤
      65*((t.val:ℝ)+1)*(weight t.val)^2 := by
    have h := (hmA.monovary hmB).sum_smul_comp_perm_le_sum_smul (σ:=σ)
    have eq (i j : Fin n) : (if j≤t then weight i.val else 0)^2=A i*B j := by dsimp [A,B]; split_ifs <;> simp
    simp_rw [eq]
    apply h.trans
    change ∑ i, A i*B i≤_
    have f (i : Fin n) : A i*B i=(if i≤t then (weight i.val)^2 else 0) := by simp [A,B,mul_ite]
    simp_rw [f]; rw [sum_prefix t (fun i => (weight i)^2)]
    simp only [weight,←pow_mul]; exact harmonic_weight_fourth _
  apply phi_le; intro σ
  let u := fun i => if σ i≤t then weight i.val else 0
  let v := fun i => if σ i≤t then z (σ i) else 0
  have agree (i) : weight i.val*firstCoords t z (σ i)=u i*v i := by by_cases h : σ i≤t <;> simp [firstCoords,u,v,h]
  simp_rw [agree]
  have vnorm : ∑ i, (v i)^2=∑ j, if j≤t then (z j)^2 else 0 := by
    have eq (i) : (v i)^2 = (fun j => if j≤t then (z j)^2 else 0) (σ i) := by by_cases h : σ i≤t <;> simp [v,h]
    simp_rw [eq]; exact Equiv.sum_comp σ (fun j => if j≤t then (z j)^2 else 0)
  have c := Real.sum_mul_le_sqrt_mul_sqrt univ u v
  rw [vnorm] at c
  apply c.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc _ ≤ Real.sqrt (65*((t.val:ℝ)+1)*(weight t.val)^2) := Real.sqrt_le_sqrt (bound σ)
       _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (weight_pos _).le]
end Paper.Lorentz




