import Paper.EllipsoidOuter
import Paper.BetaPrefix
import Paper.BetaTail

/-! A rational certificate for the million-dimensional bound in §10. -/
namespace Paper.Sylvester
open Finset ScalarPrice BetaCertificate

private theorem rounded (i y : ℕ) : y*(2*i+1) ≤ (2*i+2)*roundCoeff i y := by
  let a := y*(2*i+1)+(2*i+1)
  let d := 2*i+2
  have h : a%d<d := Nat.mod_lt _ (by dsimp [d]; omega)
  have eq := Nat.mod_add_div a d
  change y*(2*i+1) ≤ d*(a/d)
  omega

private theorem accumulates (D : ℕ) (k i y total : ℕ)
    (base : (D:ℝ)*toeplitzCoeff i≤y) (start : (D:ℝ)^2*beta i≤total) :
    (D:ℝ)^2*beta (i+k) ≤ accumulate k i y total := by
  induction k generalizing i y total with
  | zero => simpa [accumulate] using start
  | succ k ih =>
    have stepCoeff := coeff_succ i
    have rr : (y:ℝ)*(2*(i:ℝ)+1) ≤ (2*(i:ℝ)+2)*(roundCoeff i y : ℝ) := by exact_mod_cast rounded i y
    have next : (D:ℝ)*toeplitzCoeff (i+1)≤roundCoeff i y := by
      apply le_of_mul_le_mul_left (a:=(2:ℝ)*(i:ℝ)+2) _ (by positivity)
      calc ((2:ℝ)*i+2)*(D*toeplitzCoeff (i+1)) = (D*toeplitzCoeff i)*(2*i+1) := by linear_combination D * stepCoeff
           _ ≤ _ := (mul_le_mul_of_nonneg_right base (by positivity)).trans rr
    have nonneg : 0≤(D:ℝ)*toeplitzCoeff i := by unfold toeplitzCoeff; positivity
    have step := (sq_le_sq₀ nonneg (Nat.cast_nonneg y)).mpr base
    have βstep : beta (i+1)=beta i+toeplitzCoeff i^2 := Finset.sum_range_succ _ i
    have starts : (D:ℝ)^2*beta (i+1)≤((total+y*y : ℕ) : ℝ) := by
      rw [βstep]; push_cast; nlinarith only [start,step]
    simpa only [accumulate,strictNat_eq,show i+(k+1)=(i+1)+k by omega] using ih _ _ _ next starts

theorem beta_half_million : beta 500000 < 5.243254 := by
  apply beta_tail_numeric
  have sb := accumulates precision 1000 0 precision 0 (by simp [toeplitzCoeff]) (by simp [beta])
  have c : (1000000000:ℝ)*(accumulate 1000 0 precision 0 : ℝ)<3265003081*(precision:ℝ)^2 := by
    exact_mod_cast prefix_check
  have d : 0<(precision:ℝ)^2 := by norm_num [precision]
  apply lt_of_mul_lt_mul_left (a:=(precision:ℝ)^2) _ d.le
  norm_num only [Nat.zero_add] at sb
  nlinarith only [sb,c]

theorem million_value {n : ℕ} {a : Fin n → ℝ} (ha : Antitone a) (k : Fin n)
    {δ : ℝ} (hd : 0≤δ) (hn : n≤1000000) :
    2+2*ellipsoidBeta a k δ/Real.sqrt 3 < 9.21 := by
  have sub : ellipsoidDeep a k δ ⊆ Finset.univ.filter (fun i : Fin n => k < i) := by
    intro i h; have l := (Finset.mem_filter.mp h).2
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    by_contra! hi; have h' := ha hi; change a i < a k-δ at l; linarith
  have fs : Finset.univ.filter (fun i : Fin n => k < i) = Finset.Ioi k := by ext i; simp
  have card := Finset.card_le_card sub
  rw [fs,Fin.card_Ioi] at card
  have b := (beta_mono (show min (ellipsoidDeep a k δ).card (k.val+1) ≤ 500000 by omega)).trans_lt beta_half_million
  have pos := Real.sqrt_pos.mpr (by norm_num : 0<(3:ℝ))
  have lo : (1.732:ℝ)<Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : 0≤(3:ℝ))]
  unfold ellipsoidBeta
  rw [←lt_sub_iff_add_lt',div_lt_iff₀ pos]; linarith
end Paper.Sylvester
