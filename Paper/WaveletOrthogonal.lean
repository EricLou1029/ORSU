import Paper.WaveletGrid

/-! Orthogonal quarter waves on the leaf grid and Haar signs on each midpoint level. -/
noncomputable section
namespace Paper.Wavelet
open Finset

def dot (N : ℕ) (f g : ℕ → ℝ) := ∑ i∈range N,f i*g i

theorem dot_comm (N : ℕ) (f g : ℕ → ℝ) : dot N f g=dot N g f := by simp [dot,mul_comm]

theorem dot_haar (N q p : ℕ) (f : ℕ → ℝ) :
    dot N (haar q p) f=dot N (cell q (2*p)) f-dot N (cell q (2*p+1)) f := by simp [dot,haar,sub_mul,sum_sub_distrib]
theorem dot_four (N q p : ℕ) (f : ℕ → ℝ) : dot N (four q p) f=
    dot N (cell q (4*p)) f-dot N (cell q (4*p+1)) f-dot N (cell q (4*p+2)) f+
    dot N (cell q (4*p+3)) f := by simp [dot,four,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]

theorem cells_dot {N q p : ℕ} (hp : q*(p+1)≤N) (r : ℕ) :
    dot N (cell q p) (cell q r)=if p=r then (q:ℝ) else 0 := by
  rw [dot,rect_prefix_dot _ hp,rect_grid,rect_grid]
  split_ifs <;> first | omega | ring

theorem haar_dot_same {N q p : ℕ} (hp : q*(2*p+2)≤N) (r : ℕ) :
    dot N (haar q p) (haar q r)=if p=r then 2*(q:ℝ) else 0 := by
  have h (i j : ℕ) (hi : i<2*p+2) := cells_dot ((Nat.mul_le_mul_left q hi).trans hp) j
  have row (i : ℕ) (hi : i<2*p+2) :
      dot N (cell q i) (haar q r)=(if i=2*r then (q:ℝ) else 0)-(if i=2*r+1 then (q:ℝ) else 0) := by
    rw [dot_comm,dot_haar,dot_comm _ (cell q (2*r)),dot_comm _ (cell q (2*r+1)),h _ _ hi,h _ _ hi]
  rw [dot_haar,row _ (by omega),row _ (by omega)]
  by_cases eq : p=r
  · subst r; simp; ring
  · rw [if_neg eq]; simp only [if_neg (show 2*p≠2*r by omega),if_neg (show 2*p+1≠2*r+1 by omega),
      if_neg (show 2*p≠2*r+1 by omega),if_neg (show 2*p+1≠2*r by omega)]; ring

theorem four_dot_same {N q p : ℕ} (hp : q*(4*p+4)≤N) (r : ℕ) :
    dot N (four q p) (four q r)=if p=r then 4*(q:ℝ) else 0 := by
  have h (i j : ℕ) (hi : i<4*p+4) := cells_dot ((Nat.mul_le_mul_left q hi).trans hp) j
  have row (i : ℕ) (hi : i<4*p+4) :
      dot N (cell q i) (four q r)=(if i=4*r then (q:ℝ) else 0)-(if i=4*r+1 then (q:ℝ) else 0)-
       (if i=4*r+2 then (q:ℝ) else 0)+(if i=4*r+3 then (q:ℝ) else 0) := by
    rw [dot_comm,dot_four,dot_comm _ (cell q (4*r)),dot_comm _ (cell q (4*r+1)),
      dot_comm _ (cell q (4*r+2)),dot_comm _ (cell q (4*r+3)),h _ _ hi,h _ _ hi,h _ _ hi,h _ _ hi]
  rw [dot_four,row _ (by omega),row _ (by omega),row _ (by omega),row _ (by omega)]
  by_cases eq : p=r
  · subst r; simp; ring
  · rw [if_neg eq]; simp (disch := omega) only [if_neg]; ring

theorem grid_cell_dot {q t N : ℕ} (ht : 2*q∣t) (f : ℕ → ℝ)
    (hf : ∀ k,cumulative f (q*(2*k))=0) (i : ℕ) (hi : t*(i+1)≤N) : dot N (cell t i) f=0 := by
  obtain ⟨m,rfl⟩ := ht
  rw [dot,rect_prefix_dot _ hi,show 2*q*m*(i+1)=q*(2*(m*(i+1))) by ring,
    show 2*q*m*i=q*(2*(m*i)) by ring,hf,hf,sub_self]

theorem haar_dot_finer {N t q p r : ℕ} (h : 2*q∣t) (hp : t*(2*p+2)≤N) :
    dot N (haar t p) (haar q r)=0 := by
  have hc (i : ℕ) (hi : i<2*p+2) := grid_cell_dot h _ (haar_grid q r) i ((Nat.mul_le_mul_left t hi).trans hp)
  rw [dot_haar,hc _ (by omega),hc _ (by omega),sub_self]

theorem four_dot_finer {N t q p r : ℕ} (h : 2*q∣t) (hp : t*(4*p+4)≤N) :
    dot N (four t p) (four q r)=0 := by
  have hc (i : ℕ) (hi : i<4*p+4) := grid_cell_dot h _ (four_grid q r) i ((Nat.mul_le_mul_left t hi).trans hp)
  rw [dot_four,hc _ (by omega),hc _ (by omega),hc _ (by omega),hc _ (by omega)]; ring

end Paper.Wavelet
