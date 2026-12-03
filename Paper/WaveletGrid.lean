import Paper.TriangularLower
import Mathlib.Algebra.BigOperators.Intervals

/-! Finite-mesh quarter Haar waves and their cumulative integrals (Appendix H). -/
noncomputable section
namespace Paper.Wavelet
open Finset

def rect (o q i : ℕ) : ℝ := if o≤ i ∧ i<o+q then 1 else 0
def cell (q p : ℕ) := rect (q*p) q
def haar (q p i : ℕ) := cell q (2*p) i-cell q (2*p+1) i
def four (q p i : ℕ) := cell q (4*p) i-cell q (4*p+1) i-cell q (4*p+2) i+cell q (4*p+3) i
def cumulative (f : ℕ → ℝ) (n : ℕ) := ∑ i∈range n, f i

theorem rect_before (q p n : ℕ) (h : n≤q*p) : cumulative (cell q p) n=0 := by
  apply sum_eq_zero; intro i hi
  exact if_neg (fun hit => (mem_range.mp hi).not_ge (h.trans hit.1))

theorem rect_at (q p : ℕ) {t : ℕ} (ht : t≤q) : cumulative (cell q p) (q*p+t)=(t:ℝ) := by
  unfold cumulative; rw [sum_range_add,show (∑ i∈range (q*p),cell q p i)=0 from rect_before _ _ _ le_rfl,zero_add]
  calc ∑ i∈range t, cell q p (q*p+i) = ∑ _i∈range t,(1:ℝ) := by
         apply sum_congr rfl; intro i hi
         exact if_pos ⟨Nat.le_add_right ..,Nat.add_lt_add_left ((mem_range.mp hi).trans_le ht) _⟩
       _ = _ := by simp

theorem rect_after (q p n : ℕ) (hn : q*(p+1)≤n) : cumulative (cell q p) n=(q:ℝ) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  subst n
  unfold cumulative; rw [sum_range_add,Nat.mul_add_one,show (∑ i∈range (q*p+q),cell q p i)=(q:ℝ) from rect_at _ _ le_rfl]
  have none : ∑ i∈range t,cell q p (q*p+q+i)=0 := sum_eq_zero (fun i _ => if_neg (fun h => h.2.not_ge (Nat.le_add_right _ i)))
  rw [none,add_zero]

theorem rect_grid (q p k : ℕ) : cumulative (cell q p) (q*k)=if p<k then (q:ℝ) else 0 := by
  split_ifs with h
  · exact rect_after _ _ _ (Nat.mul_le_mul_left _ h)
  · exact rect_before _ _ _ (Nat.mul_le_mul_left _ (le_of_not_gt h))

theorem pref_haar (q p n : ℕ) : cumulative (haar q p) n=cumulative (cell q (2*p)) n-cumulative (cell q (2*p+1)) n := by
  simp [cumulative,haar,sum_sub_distrib]

theorem pref_four (q p n : ℕ) : cumulative (four q p) n=cumulative (cell q (4*p)) n-cumulative (cell q (4*p+1)) n-
    cumulative (cell q (4*p+2)) n+cumulative (cell q (4*p+3)) n := by simp [cumulative,four,sum_sub_distrib,sum_add_distrib]

theorem haar_grid (q p k : ℕ) : cumulative (haar q p) (q*(2*k))=0 := by
  rw [pref_haar,rect_grid,rect_grid]
  by_cases h : p<k
  · rw [if_pos (by omega),if_pos (by omega)]; ring
  · rw [if_neg (by omega),if_neg (by omega)]; ring

theorem four_grid (q p k : ℕ) : cumulative (four q p) (q*(2*k))=0 := by
  rw [pref_four,rect_grid,rect_grid,rect_grid,rect_grid]
  by_cases h : k≤2*p
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]; ring
  by_cases h' : k=2*p+1
  · rw [if_pos (by omega),if_pos (by omega),if_neg (by omega),if_neg (by omega)]; ring
  · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),if_pos (by omega)]; ring

theorem rect_prefix_dot (f : ℕ → ℝ) {q p N : ℕ} (h : q*(p+1)≤N) :
    (∑ i∈range N,cell q p i * f i)=cumulative f (q*(p+1))-cumulative f (q*p) := by
  have eq {k : ℕ} (hk : k≤N) : (∑ i∈range N, if i<k then f i else 0)=cumulative f k := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [sum_range_add, sum_eq_zero (s:=range t) (fun i _ => if_neg (not_lt.mpr (Nat.le_add_right k i))),add_zero]
    exact sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
  rw [←eq h,←eq ((Nat.mul_le_mul_left _ (Nat.le_succ p)).trans h),←sum_sub_distrib]
  apply sum_congr rfl; intro i _
  dsimp [cell,rect]; rw [Nat.mul_add_one]
  split_ifs <;> first | omega | ring

theorem root_quarters (q p : ℕ) {t : ℕ} (ht : t≤q) :
    cumulative (four q p) (q*(4*p)+t)=t ∧
    cumulative (four q p) (q*(4*p+1)+t)=(q:ℝ)-t ∧
    cumulative (four q p) (q*(4*p+2)+t)=-(t:ℝ) ∧
    cumulative (four q p) (q*(4*p+3)+t)=(t:ℝ)-q := by
  have scale (a b : ℕ) (h : a<b) : q*a+t≤q*b :=
    (Nat.add_le_add_left ht _).trans (by rw [←Nat.mul_add_one]; exact Nat.mul_le_mul_left _ h)
  have post (a b : ℕ) (h : a<b) : q*(a+1)≤q*b+t :=
    (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right ..)
  simp only [pref_four,rect_at _ _ ht]
  constructor
  · rw [rect_before _ _ _ (scale _ _ (by omega)),rect_before _ _ _ (scale _ _ (by omega)),
      rect_before _ _ _ (scale _ _ (by omega))]; ring
  constructor
  · rw [rect_after _ _ _ (post _ _ (by omega)),rect_before _ _ _ (scale _ _ (by omega)),
      rect_before _ _ _ (scale _ _ (by omega))]; ring
  constructor
  · rw [rect_after _ _ _ (post _ _ (by omega)),rect_after _ _ _ (post _ _ (by omega)),
      rect_before _ _ _ (scale _ _ (by omega))]; ring
  · rw [rect_after _ _ _ (post _ _ (by omega)),rect_after _ _ _ (post _ _ (by omega)),
      rect_after _ _ _ (post _ _ (by omega))]; ring

end Paper.Wavelet
