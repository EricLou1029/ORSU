import Paper.ThresholdFactor
import Paper.ThresholdEnergy
import Paper.ThresholdGram

/-! The reciprocal spectral symbol is within three of its nested threshold mask. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts JointOuter Matrix Set
open scoped Pointwise
variable {s r : ℕ}

private def uScale (x : ℝ) (S : ℤ) := if S<level x then -(scale (level x) S) else x/scale (level x) S
private def vScale (x : ℝ) (R : ℤ) := if level x<R then x/scale R (level x) else scale R (level x)

private theorem u_bound {x : ℝ} (hx : 0<x) (S : ℤ) :
    uScale x S ^2*(2*x)⁻¹≤weight (level x) S := by
  by_cases h : S<level x
  · simpa [uScale,h,weight,h.le] using (scale_bounds hx S).1
  · by_cases he : S=level x
    · subst S; simpa [uScale,weight] using (scale_bounds hx (level x)).2
    · simpa [uScale,h,weight,show ¬S≤level x by omega] using (scale_bounds hx S).2

private theorem v_bound {x : ℝ} (hx : 0<x) (R : ℤ) :
    vScale x R ^2*(2*x)⁻¹≤weight R (level x) := by
  by_cases h : level x<R
  · simpa [vScale,h,weight,h.le,scale_comm R] using (scale_bounds hx R).2
  · by_cases he : R=level x
    · subst R; simpa [vScale,weight] using (scale_bounds hx (level x)).1
    · simpa [vScale,h,weight,show ¬level x≤R by omega,scale_comm R] using (scale_bounds hx R).1

/-- Finite Gram factors, placed in the level-pair blocks of the row and column,
prove the dimension-independent Schur distance of Lemma 9.1. -/
theorem schur_distance (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i) :
    ‖schurMultiplier (cauchy g a)-schurMultiplier (threshold g a)‖≤3 := by
  classical
  let b := fun i => if a i=0 then 1 else a i
  have hb (i) : 0<b i := by dsimp [b]; split_ifs with h <;> grind [ha i]
  let spec : Fin s ⊕ Fin r → ℝ := Sum.elim g b
  obtain ⟨m,w,hw,k2⟩ := cauchy_factors spec (fun i => by cases i with | inl j => exact hg j | inr j => exact hb j)
  let R := Finset.univ.image (fun j => level (g j))
  let S := Finset.univ.image (fun i => level (a i))
  let row := fun j : Fin s => (⟨level (g j),Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : R)
  let col := fun i : Fin r => (⟨level (a i),Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S)
  let I := R × S × Fin m
  let u (j : Fin s) (k : I) := if k.1=row j then uScale (g j) k.2.1.val * w (.inl j) k.2.2 else 0
  let v (i : Fin r) (k : I) := if a i=0 then 0 else if k.2.1=col i then vScale (a i) k.1.val * w (.inr i) k.2.2 else 0
  rw [←schur_sub]
  apply schur_factor_bound _ u v (by norm_num)
  · intro j i
    by_cases hz : a i=0
    · simp [v,hz,cauchy,threshold,(hg j).ne']
    · have factor : ∑ k : I, u j k*v i k =
          uScale (g j) (col i).val * vScale (a i) (row j).val * (g j+a i)⁻¹ := by
        simp only [I,Fintype.sum_prod_type,u,v,hz,if_false,ite_mul,mul_ite,zero_mul,mul_zero,
          Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
        have eq (k) : uScale (g j) (col i).val*w (.inl j) k*(vScale (a i) (row j).val*w (.inr i) k) =
          (uScale (g j) (col i).val*vScale (a i) (row j).val)*(w (.inl j) k*w (.inr i) k) := by ring
        simp_rw [eq]; rw [←Finset.mul_sum,hw]; simp [spec,b,hz]
      rw [factor]
      change uScale (g j) (level (a i))*vScale (a i) (level (g j))*(g j+a i)⁻¹=_
      let q := scale (level (g j)) (level (a i))
      have hp := scale_pos (level (g j)) (level (a i))
      have hs := add_pos_of_pos_of_nonneg (hg j) (ha i)
      by_cases h : level (a i)<level (g j)
      · simp [uScale,vScale,h,threshold,hz,cauchy,Matrix.sub_apply]; field_simp [hp.ne',hs.ne']; ring
      · simp [uScale,vScale,h,threshold,hz,cauchy,Matrix.sub_apply]; field_simp [hp.ne',hs.ne']
  · intro j
    have hb' (y : S) : ∑ k, (uScale (g j) y * w (.inl j) k)^2 ≤ weight (level (g j)) y := by
      simp only [mul_pow,←Finset.mul_sum,k2]; exact u_bound (hg j) y
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hb' y)
    change ∑ k : R × S × Fin m, (u j k)^2≤3
    simp only [Fintype.sum_prod_type,u,ite_pow,zero_pow,OfNat.ofNat_ne_zero,ne_eq,
      not_false_eq_true,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    apply bound.trans
    simpa [Finset.sum_attach] using sum_weight_le_three (level (g j)) S
  · intro i
    by_cases hz : a i=0
    · simp [v,hz]
    · have hb' (y : R) : ∑ k, (vScale (a i) y * w (.inr i) k)^2 ≤ weight (level (a i)) y := by
        simp only [mul_pow,←Finset.mul_sum,k2]
        change _ * (2*b i)⁻¹ ≤ _
        rw [show b i=a i by simp [b,hz],weight_symm]; exact v_bound (lt_of_le_of_ne (ha i) (Ne.symm hz)) y
      have bound := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hb' y)
      change ∑ k : R × S × Fin m, (v i k)^2≤3
      simp only [Fintype.sum_prod_type,v,hz,if_false,ite_pow,zero_pow,OfNat.ofNat_ne_zero,ne_eq,
        not_false_eq_true,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
        Finset.mem_univ,if_true]
      apply bound.trans
      simpa [Finset.sum_attach] using sum_weight_le_three (level (a i)) R

theorem threshold_body_comparison (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i)
    (i₀ : Fin r) (hz : a i₀=0) :
    schurBody (threshold g a) ⊆ (4:ℝ) • schurBody (cauchy g a) ∧
      schurBody (cauchy g a) ⊆ (4:ℝ) • schurBody (threshold g a) := by
  have h := schur_distance g a hg ha
  exact ⟨body_four_of_distance _ _ i₀ (fun j => by simp [cauchy,hz,(hg j).ne']) ((norm_sub_rev (schurMultiplier (threshold g a)) (schurMultiplier (cauchy g a))).le.trans h),
    body_four_of_distance _ _ i₀ (fun j => by simp [threshold,hz]) h⟩
end Paper.Threshold

