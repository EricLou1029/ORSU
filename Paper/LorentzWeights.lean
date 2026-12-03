import Paper.HarmonicFactor
/-! Discrete fourth moment of the reciprocal harmonic weights in Appendix G. -/
noncomputable section
namespace Paper.Lorentz
open Paper.Sylvester Finset

private theorem hs_mono : Monotone harmonicSum := by
  intro i j h
  unfold harmonicSum
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; positivity)

private theorem hs_one (i : ℕ) : 1≤harmonicSum (i+1) := by
  have h := hs_mono (show 1 ≤ i+1 by omega)
  norm_num [harmonicSum] at h ⊢
  exact h

private theorem sum_parts (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range k, f i = k*f k + ∑ j∈range k, ((j:ℝ)+1)*(f j-f (j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ (f:=fun j => ((j:ℝ)+1)*(f j-f (j+1))),ih]
    push_cast; ring

private theorem power_increment {x y : ℝ} (hy : 0≤y) (hxy : y≤x) (p : ℕ) :
    x^(p+1)-y^(p+1)≤((p:ℝ)+1)*(x-y)*x^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc x^(p+1+1)-y^(p+1+1)=x*(x^(p+1)-y^(p+1))+(x-y)*y^(p+1) := by ring
         _ ≤ x*(((p:ℝ)+1)*(x-y)*x^p)+(x-y)*x^(p+1) :=
           add_le_add (mul_le_mul_of_nonneg_left ih (hy.trans hxy))
             (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (sub_nonneg.mpr hxy))
         _ = _ := by push_cast; ring

/-- The p-th moment of the finite harmonic losses is bounded by p factorial,
with no continuum approximation. -/
theorem harmonic_loss_moment (k p : ℕ) :
    ∑ i∈range (k+1), (harmonicSum (k+1)-harmonicSum (i+1))^p ≤ ((k:ℝ)+1)*p.factorial := by
  let d := fun i => harmonicSum (k+1)-harmonicSum (i+1)
  change ∑ i∈range (k+1), (d i)^p ≤ _
  have dpos (i) (hi : i≤k) : 0≤d i := sub_nonneg.mpr (hs_mono (by omega))
  have end0 : d k=0 := sub_self _
  have diff (i : ℕ) : d i-d (i+1)=1/((i:ℝ)+2) := by
    simp only [d,harmonicSum,sum_range_succ (n:=i+1),Nat.cast_add,Nat.cast_one]
    ring
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,end0,zero_pow (by omega),add_zero,sum_parts (fun i => (d i)^(p+1)) k,end0,zero_pow (by omega),mul_zero,zero_add]
    have term (j : ℕ) (hj : j∈range k) : ((j:ℝ)+1)*((d j)^(p+1)-(d (j+1))^(p+1)) ≤ ((p:ℝ)+1)*(d j)^p := by
      have hk := mem_range.mp hj
      have dec : d (j+1)≤d j := by
        have he := diff j
        have hv : 0≤1/((j:ℝ)+2) := by positivity
        linarith
      have x := power_increment (dpos (j+1) (by omega)) dec p
      rw [diff j] at x
      calc _ ≤ ((j:ℝ)+1)*(((p:ℝ)+1)*(1/((j:ℝ)+2))*(d j)^p) := mul_le_mul_of_nonneg_left x (by positivity)
           _ = (((j:ℝ)+1)/((j:ℝ)+2))*(((p:ℝ)+1)*(d j)^p) := by ring
           _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (by positivity) (pow_nonneg (dpos j hk.le) _))
              ((div_le_one (by positivity)).mpr (by linarith))
    calc _ ≤ ∑ j∈range k, ((p:ℝ)+1)*(d j)^p := sum_le_sum term
         _ ≤ ∑ j∈range (k+1), ((p:ℝ)+1)*(d j)^p := by rw [sum_range_succ,end0]; exact le_add_of_nonneg_right (by positivity)
         _ ≤ _ := by
           rw [←mul_sum,Nat.factorial_succ]; push_cast
           nlinarith only [mul_le_mul_of_nonneg_left ih (show (0:ℝ)≤p+1 by positivity)]

/-- The bound 65 used for the fourth moment of the Lorentz envelope. -/
theorem harmonic_weight_fourth (k : ℕ) :
    ∑ i∈range (k+1), (harmonicSum (i+1))⁻¹^4 ≤ 65*((k:ℝ)+1)*(harmonicSum (k+1))⁻¹^4 := by
  let d := fun i => harmonicSum (k+1)-harmonicSum (i+1)
  have term (i : ℕ) (hi : i∈range (k+1)) :
      (harmonicSum (i+1))⁻¹^4≤(harmonicSum (k+1))⁻¹^4*(1+d i)^4 := by
    have h := hs_one i
    have hp := hs_one k
    have hdk : 0≤d i := sub_nonneg.mpr (hs_mono (by have := mem_range.mp hi; omega))
    have q : (harmonicSum (i+1))⁻¹ ≤ (harmonicSum (k+1))⁻¹*(1+d i) := by
      rw [inv_mul_eq_div,le_div_iff₀ (by linarith),←div_eq_inv_mul,div_le_iff₀ (by linarith)]
      dsimp [d] at hdk ⊢; nlinarith [mul_nonneg (by linarith : 0≤harmonicSum (i+1)-1) hdk]
    rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) q _
  have conv (p : ℕ) := harmonic_loss_moment k p
  change ∀ p, ∑ i∈range (k+1), (d i)^p≤_ at conv
  have hpow : ∑ i∈range (k+1), (1+d i)^4≤65*((k:ℝ)+1) := by
    simp_rw [show ∀ i, (1+d i)^4=1+4*(d i)^1+6*(d i)^2+4*(d i)^3+(d i)^4 from fun i => by ring]
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,mul_one]
    have h1 := conv 1; have h2 := conv 2; have h3 := conv 3; have h4 := conv 4
    norm_num [Nat.factorial] at h1 h2 h3 h4; simp only [pow_one]; linarith
  calc _ ≤ ∑ i∈range (k+1), (harmonicSum (k+1))⁻¹^4*(1+d i)^4 := sum_le_sum term
       _ ≤ _ := by rw [←mul_sum]; nlinarith only [mul_le_mul_of_nonneg_left hpow (by positivity : 0≤(harmonicSum (k+1))⁻¹^4)]
end Paper.Lorentz

