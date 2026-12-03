import Paper.WaveletFamilies
import Paper.WaveletMidpoints

/-! The diagonal pairing of each normalized quarter wave with its midpoint test. -/
noncomputable section
namespace Paper.Wavelet
open Finset

private theorem level_pair {D : ℕ} (I : Interval D) (k : Fin D) (hk : I.1.val<k.val) :
    (quarter D I.1.val:ℝ)/2*(2*(half k.val I.1.val:ℝ)) ≤
      dot (2^k.val) (haar (half k.val I.1.val) I.2.val)
        (sample (2^(D-k.val-1)) (quarter D I.1.val) I.2.val) := by
  have ending := half_end hk I.2.isLt
  by_cases he : k.val=I.1.val+1
  · have ha : half k.val I.1.val=1 := by unfold half; rw [show k.val-I.1.val-1=0 by omega,pow_zero]
    have ea : 2^(D-k.val-1)=quarter D I.1.val := by unfold quarter; congr 1; omega
    rw [ha] at ending ⊢
    rw [ea,first_midpoints (by simpa using ending)]; push_cast; linarith [Nat.cast_nonneg (quarter D I.1.val) (α:=ℝ)]
  · let r := 2^(k.val-I.1.val-2)
    let t := 2^(D-k.val-1)
    have hh : half k.val I.1.val=2*r := by
      dsimp [half,r]; rw [←pow_succ']; congr 1; omega
    have hq : quarter D I.1.val=2*r*t := by
      dsimp [quarter,r,t]; rw [←pow_succ',←pow_add]; congr 1; omega
    rw [hh] at ending ⊢; rw [hq]
    change _≤dot _ _ (sample t (2*r*t) _)
    rw [fine_midpoints ending]; push_cast; ring_nf; rfl

private theorem level_score {D : ℕ} (a : Fin D → ℝ) (I : Interval D) (k : Fin D) :
    (quarter D I.1.val:ℝ)/2 * (if I.1.val<k.val then (a k)^2/(2^I.1.val:ℕ) else 0) ≤
    ∑ j : Fin (2^k.val),weight a k*output a I ⟨k,j⟩*cumulative (input I) (boundary D ⟨k,j⟩) := by
  by_cases hk : I.1.val<k.val
  · rw [if_pos hk,←weight_scale a k I.1.val hk]
    have key := mul_le_mul_of_nonneg_left (level_pair I k hk) (sq_nonneg (weight a k))
    calc _ = (weight a k)^2*((quarter D I.1.val:ℝ)/2*(2*(half k.val I.1.val:ℝ))) := by ring
         _ ≤ _ := key
         _ = _ := by rw [dot,←Fin.sum_univ_eq_sum_range,mul_sum]; apply sum_congr rfl; intro j _; simp [output,hk,sample,input,boundary]; ring
  · simp [output,hk]

theorem raw_pairing {D : ℕ} (a : Fin D → ℝ) (I : Interval D) :
    (quarter D I.1.val:ℝ)/2*(energy a I.1.val/(2^I.1.val:ℕ)) ≤
      ∑ y : Row D,weight a y.1*output a I y*cumulative (input I) (boundary D y) := by
  rw [Fintype.sum_sigma,energy,sum_div,mul_sum]; apply sum_le_sum; intro k _
  by_cases h : I.1.val<k.val <;> simpa [h] using level_score a I k

theorem input_unit {D : ℕ} (I : Interval D) :
    inputScale I^2 * (4*(quarter D I.1.val:ℝ))=1 := by
  have he : 4*(quarter D I.1.val:ℝ)*(2^I.1.val:ℕ)=(2^D:ℕ) := by
    exact_mod_cast quarter_length (show I.1.val+2≤D by omega)
  rw [inputScale,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp; push_cast at *; nlinarith only [he]

theorem output_norm_le {D : ℕ} (a : Fin D → ℝ) (I : Interval D) :
    outputScale a I^2*(energy a I.1.val/(2^I.1.val:ℕ))≤1 := by
  rw [outputScale,div_pow,Real.sq_sqrt (by positivity),tailLength_sq]
  by_cases hz : energy a I.1.val=0
  · simp [hz]
  · apply le_of_eq; field_simp

theorem normalized_pairing {D : ℕ} (a : Fin D → ℝ) (I : Interval D) :
    tailLength a I.1.val/(8*(2^I.1.val:ℕ)) ≤
      (Real.sqrt (2^D:ℕ))⁻¹*inputScale I*outputScale a I*
        ∑ y : Row D,weight a y.1*output a I y*cumulative (input I) (boundary D y) := by
  let b := tailLength a I.1.val
  have hb : 0≤b := Real.sqrt_nonneg _
  have b2 : b^2=energy a I.1.val := tailLength_sq _ _
  have scale : 0≤(Real.sqrt (2^D:ℕ))⁻¹*inputScale I*outputScale a I := by
    unfold inputScale outputScale tailLength; positivity
  have h := mul_le_mul_of_nonneg_left (raw_pairing a I) scale
  apply le_trans (le_of_eq ?_) h
  change b/(8*(2^I.1.val:ℕ))=(_*_*_)*(_/2*(energy a I.1.val/_))
  by_cases eq : b=0
  · rw [←b2,eq]; simp
  · have len : 4*(quarter D I.1.val:ℝ)*(2^I.1.val:ℕ)=(2^D:ℕ) := by
      exact_mod_cast quarter_length (show I.1.val+2≤D by omega)
    change b/(8*(2^I.1.val:ℕ))=(Real.sqrt (2^D:ℕ))⁻¹*(Real.sqrt (2^I.1.val:ℕ)/Real.sqrt (2^D:ℕ))*
      (Real.sqrt (2^I.1.val:ℕ)/b)*((quarter D I.1.val:ℝ)/2*(energy a I.1.val/(2^I.1.val:ℕ)))
    rw [←b2]
    field_simp [eq,show Real.sqrt (2^D:ℕ)≠0 by positivity]
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast at *; nlinarith only [len]

end Paper.Wavelet
