import Paper.TriangularLower
import Mathlib.Analysis.InnerProductSpace.SingularValues

/-! The sine and cosine singular-vector pairs of the triangular matrix. -/
noncomputable section
namespace Paper.TriangularModes
open ScalarPrice ExactLifts TriangularLower Matrix Real Finset
open scoped RealInnerProductSpace
variable {n : ℕ}

def angle (j : Fin n) : ℝ := (2*(j:ℝ)+1)*π/(2*(n:ℝ)+1)
def sigma (j : Fin n) : ℝ := (2*sin (angle j/2))⁻¹
def sine (j : Fin n) (i : ℕ) := sin ((i:ℝ)*angle j)
def cosine (j : Fin n) (i : ℕ) := cos (((i:ℝ)+1/2)*angle j)

theorem angle_bounds (j : Fin n) : 0<angle j ∧ angle j<π := by
  have den : 0<2*(n:ℝ)+1 := by positivity
  have lt : (j:ℝ)<n := by exact_mod_cast j.isLt
  refine ⟨by unfold angle; positivity,?_⟩
  rw [angle,div_lt_iff₀ den]
  nlinarith [mul_pos (sub_pos.mpr lt) pi_pos]

theorem angle_strict : StrictMono (@angle n) := by
  intro i j h
  dsimp only [angle]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_right _ pi_pos
  have ij : (i:ℝ)<j := by exact_mod_cast h
  linarith

theorem sigma_pos (j : Fin n) : 0<sigma j := by
  have h := angle_bounds j
  exact inv_pos.mpr (mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])))

theorem sigma_strict : StrictAnti (@sigma n) := by
  intro i j h
  apply inv_lt_inv₀ (inv_pos.mp (sigma_pos j)) (inv_pos.mp (sigma_pos i)) |>.mpr
  apply mul_lt_mul_of_pos_left _ zero_lt_two
  apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [(angle_bounds i).1,(angle_bounds j).2,angle_strict h,pi_pos]

theorem end_cosine (j : Fin n) : cosine j n=0 := by
  have eq : ((n:ℝ)+1/2)*angle j = π/2+(j:ℝ)*π := by
    unfold angle; field_simp; ring
  rw [cosine,eq,cos_add_nat_mul_pi,cos_pi_div_two,mul_zero]

theorem sine_step (j : Fin n) (i : ℕ) :
    sine j (i+1)-sine j i=2*sin (angle j/2)*cosine j i := by
  simp only [sine,cosine,Nat.cast_add,Nat.cast_one,sin_sub_sin]
  ring_nf

theorem cosine_step (j : Fin n) (i : ℕ) :
    cosine j i-cosine j (i+1)=2*sin (angle j/2)*sine j (i+1) := by
  rw [cosine,cosine,Real.cos_sub_cos,sine]
  push_cast
  have h₁ : ((((i:ℝ)+1/2)*angle j+((i:ℝ)+1+1/2)*angle j)/2)=((i:ℝ)+1)*angle j := by ring
  have h₂ : ((((i:ℝ)+1/2)*angle j-((i:ℝ)+1+1/2)*angle j)/2)= -(angle j/2) := by ring
  rw [h₁,h₂,sin_neg]; ring

theorem prefix_sums (f : ℕ → ℝ) (i : Fin n) :
    ((mask n)*ᵥ(fun t : Fin n => f (t.val+1)-f t.val)) i=f (i.val+1)-f 0 := by
  change (∑ j : Fin n,(if j.val ≤ i.val then (1:ℝ) else 0)*(f (j.val+1)-f j.val))=_
  simp only [ite_mul,one_mul,zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then f (j+1)-f j else 0),sum_ite]
  simp only [sum_const_zero,add_zero]
  have he : (range n).filter (fun j => j ≤ i.val)=range (i.val+1) := by ext j; simp; omega
  rw [he,sum_range_sub]

theorem suffix_sums (f : ℕ → ℝ) (i : Fin n) :
    ((mask n)ᵀ*ᵥ(fun t : Fin n => f t.val-f (t.val+1))) i=f i.val-f n := by
  change (∑ j : Fin n,(if i.val ≤ j.val then (1:ℝ) else 0)*(f j.val-f (j.val+1)))=_
  simp only [ite_mul,one_mul,zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val≤j then f j-f (j+1) else 0),sum_ite]
  simp only [sum_const_zero,add_zero]
  have he : (range n).filter (fun j => i.val≤j)=Ico i.val n := by ext j; simp [and_comm]
  rw [he,←neg_sub (f n),←sum_Ico_sub f i.isLt.le,←sum_neg_distrib]
  exact sum_congr rfl fun j _ => (neg_sub ..).symm

def leftMode (j : Fin n) : Space n := WithLp.toLp 2 (fun i : Fin n => sine j (i.val+1))
def rightMode (j : Fin n) : Space n := WithLp.toLp 2 (fun i : Fin n => cosine j i.val)

theorem singular_pair (j : Fin n) :
    (mask n).toEuclideanLin (rightMode j)=sigma j • leftMode j ∧
    (mask n).toEuclideanLin.adjoint (leftMode j)=sigma j • rightMode j := by
  let a := 2*sin (angle j/2)
  have ha : a≠0 := (inv_pos.mp (sigma_pos j)).ne'
  constructor
  · ext i
    have h := prefix_sums (sine j) i
    simp only [sine_step,show sine j 0=0 by simp [sine],sub_zero] at h
    change ((mask n)*ᵥ(a • (fun t : Fin n => cosine j t.val))) i=sine j (i.val+1) at h
    rw [mulVec_smul] at h
    change ((mask n)*ᵥ(fun t : Fin n => cosine j t.val)) i = a⁻¹*sine j (i.val+1)
    change a*_=_ at h
    rw [←h,inv_mul_cancel_left₀ ha]
  · rw [←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext i
    have h := suffix_sums (cosine j) i
    simp only [cosine_step,end_cosine,sub_zero] at h
    change ((mask n)ᵀ*ᵥ(a • (fun t : Fin n => sine j (t.val+1)))) i=cosine j i.val at h
    rw [mulVec_smul] at h
    change ((mask n)ᵀ*ᵥ(fun t : Fin n => sine j (t.val+1))) i = a⁻¹*cosine j i.val
    change a*_=_ at h
    rw [←h,inv_mul_cancel_left₀ ha]

end Paper.TriangularModes
