import Paper.WaveletScore
import Paper.WaveletContraction
import Paper.ExactLiftsStatement
import Paper.Extension

/-! Proposition H.1. Support of the triangular Schur body in dyadic midpoint directions. -/
noncomputable section
namespace Paper.Wavelet
open Set Finset ScalarPrice Paper.ExactLifts Matrix Paper.TriangularLower
open scoped RealInnerProductSpace

def midpointDirection {D : ℕ} (a : Fin D → ℝ) (j : Fin (2^D-1)) :=
  weight a ((rowEquiv D).symm j).1

private theorem mask_sum {D : ℕ} (y : Row D) (f : ℕ → ℝ) :
    (∑ j : Fin (2^D-1),mask _ (rowIndex y) j*f j.val)=cumulative f (boundary D y) := by
  let n := 2^D-1
  let b := boundary D y
  have hb : 0<b := boundary_pos y
  have he : b≤n := by have h := boundary_lt y; dsimp [n,b]; omega
  let g := fun j : ℕ => if j<b then f j else 0
  calc _ = ∑ j : Fin n,g j.val := by
         apply sum_congr rfl; intro j _
         change (if j.val≤b-1 then (1:ℝ) else 0)*_=_
         by_cases hj : j.val<b <;> simp [g,hj,show (j.val≤b-1) ↔ j.val<b by omega]
       _ = cumulative g n := Fin.sum_univ_eq_sum_range g n
       _ = cumulative g b := trim he g (fun i hi => if_neg (not_lt.mpr hi))
       _ = _ := sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))

/-- A single element of the actual triangular Schur body realizes at least
the right-hand side of the manuscript's dyadic support bound. -/
theorem midpoint_witness (D : ℕ) (a : Fin D → ℝ) :
    ∃ z∈schurBody (mask (2^D-1)),
      (1/8:ℝ)*(∑ l : Fin (D-1),tailLength a l.val)≤∑ j,midpointDirection a j*z j := by
  classical
  let n := 2^D-1
  let N := 2^D
  let e := rowEquiv D
  let h (I : Interval D) (j : ℕ) := inputScale I*input I j
  let v (I : Interval D) (y : Row D) := outputScale a I*output a I y
  let c := (Real.sqrt (N:ℝ))⁻¹
  let Y : Mat n n := fun y j => cross h v (e.symm y) j.val
  have hi : Orthonormal ℝ (fun I => (WithLp.toLp 2 (fun j : Fin N => h I j.val) : EuclideanSpace ℝ (Fin N))) := by
    apply orthonormal_iff_ite.mpr; intro I J
    rw [inner_coordinates]
    change (∑ j : Fin N,h I j.val*h J j.val)=_
    calc _ = (inputScale I*inputScale J)*dot N (input I) (input J) := by
           rw [dot,←Fin.sum_univ_eq_sum_range,mul_sum]; apply sum_congr rfl; intro j _; dsimp [h]; ring
         _ = _ := by
           rw [input_dot]; by_cases eq : I=J
           · subst J; simp only [if_true,←pow_two,input_unit]
           · simp [eq]
  have vd (I J : Interval D) : (∑ y : Row D,v I y*v J y)=
      (outputScale a I*outputScale a J)*(if I=J then energy a I.1.val/(2^I.1.val:ℕ) else 0) := by
    rw [←output_dot,mul_sum]; apply sum_congr rfl; intro y _; dsimp [v]; ring
  have contract : contraction Y 1 := cross_contraction (Nat.sub_le _ _) e h v hi
    (fun I J hd => by rw [vd,if_neg hd,mul_zero])
    (fun I => by simp_rw [pow_two]; rw [vd,if_pos rfl,←pow_two]; exact output_norm_le _ _)
  let z : Vec n := fun y => ∑ j,mask n y j*Y y j*c
  have cn : ∑ _i : Fin n,c^2≤(1:ℝ)^2 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_pow]
    change (n:ℝ)*(Real.sqrt (N:ℝ))⁻¹^2≤1
    rw [inv_pow,Real.sq_sqrt (by positivity),←div_eq_mul_inv,div_le_one (by dsimp [N]; positivity)]
    exact_mod_cast Nat.sub_le _ _
  have hz : z∈schurBody (mask n) := by rw [schurBody_eq_factors]; exact ⟨Y,fun _ => c,contract,cn,fun _ => rfl⟩
  have row (y : Row D) : z (e y)=∑ I : Interval D,c*inputScale I*outputScale a I*output a I y*cumulative (input I) (boundary D y) := by
    change (∑ j : Fin n,mask n (e y) j*(∑ I,h I j.val*v I (e.symm (e y)))*c)=_
    simp only [e.symm_apply_apply,mul_sum,sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro I _
    rw [←mask_sum y,mul_sum]; apply sum_congr rfl; intro j _; dsimp [h,v]
    change mask n (e y) j*(inputScale I*input I j.val*(outputScale a I*output a I y))*c=
      _*(mask n (e y) j*input I j.val); ring
  refine ⟨z,hz,?_⟩
  rw [←e.sum_comp (fun j => midpointDirection a j*z j)]
  have w (y : Row D) : midpointDirection a (e y)=weight a y.1 := by change weight a (e.symm (e y)).1=_; rw [e.symm_apply_apply]
  simp_rw [w,row,mul_sum]; rw [sum_comm]
  calc _ = ∑ I : Interval D,tailLength a I.1.val/(8*(2^I.1.val:ℕ)) := by
         rw [Fintype.sum_sigma]; apply sum_congr rfl; intro l _
         change _=∑ _ : Fin (2^l.val),tailLength a l.val/(8*(2^l.val:ℕ))
         simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
         field_simp
       _ ≤ _ := by
         apply sum_le_sum; intro I _
         apply (normalized_pairing a I).trans_eq; rw [mul_sum]
         apply sum_congr rfl; intro y _; change c*_*_*(_*_*_)=_; ring

/-- The support-function form of Proposition H.1, with 0-based level
indexing (level k+1 has 2^k midpoint rows). -/
theorem midpoint_support (D : ℕ) (a : Fin D → ℝ) :
    (1/8:ℝ)*(∑ l : Fin (D-1),tailLength a l.val) ≤
      sSup ((fun z : Vec (2^D-1) => ∑ j,midpointDirection a j*z j) '' schurBody (mask _)) := by
  obtain ⟨z,hz,hw⟩ := midpoint_witness D a
  refine hw.trans (le_csSup ?_ ⟨z,hz,rfl⟩)
  have ck : IsCompact (schurBody (mask (2^D-1))) := by rw [schurBody_eq_factors]; exact factors_compact _ zero_le_one zero_le_one
  exact ck.bddAbove_image (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).continuousOn

end Paper.Wavelet
