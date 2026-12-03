import Paper.WaveletOrthogonal

/-! Exact finite midpoint sums of the integrated four-quarter wave. -/
noncomputable section
namespace Paper.Wavelet
open Finset

theorem cell_dot_shift {N q p : ℕ} (h : q*(p+1)≤N) (f : ℕ → ℝ) :
    dot N (cell q p) f=∑ i∈range q,f (q*p+i) := by
  rw [dot,rect_prefix_dot _ h,Nat.mul_add_one,cumulative,sum_range_add]
  change _- (∑ i∈range (q*p),f i)=_; ring

theorem haar_dot_shift {N q p : ℕ} (h : q*(2*p+2)≤N) (f : ℕ → ℝ) :
    dot N (haar q p) f=(∑ i∈range q,f (q*(2*p)+i))-(∑ i∈range q,f (q*(2*p+1)+i)) := by
  rw [dot_haar,cell_dot_shift ((Nat.mul_le_mul_left q (show 2*p+1≤2*p+2 by omega)).trans h),cell_dot_shift h]

def sample (v q p j : ℕ) := cumulative (four q p) (v*(2*j+1))

theorem first_midpoints {N q p : ℕ} (h : 2*p+2≤N) :
    dot N (haar 1 p) (sample q q p)=2*(q:ℝ) := by
  rw [haar_dot_shift (by simpa using h)]; simp only [sum_range_one,one_mul,Nat.add_zero,sample]
  have hq := root_quarters q p (le_rfl : q≤q)
  rw [show q*(2*(2*p)+1)=q*(4*p)+q by ring,
    show q*(2*(2*p+1)+1)=q*(4*p+2)+q by ring,hq.1,hq.2.2.1]; ring

theorem fine_midpoints {N r v p : ℕ} (h : (2*r)*(2*p+2)≤N) :
    dot N (haar (2*r) p) (sample v (2*r*v) p)=2*(2*r*v:ℕ)*r := by
  let q := 2*r*v
  have block (j : ℕ) (i : ℕ) : v*(2*(r*(4*p+j)+i)+1)=q*(4*p+j)+v*(2*i+1) := by dsimp [q]; ring
  have phase (i : ℕ) (hi : i<r) : v*(2*i+1)≤q := by
    change _≤2*r*v; rw [Nat.mul_comm v]; exact Nat.mul_le_mul_right _ (by omega)
  let f := sample v q p
  have score (i : ℕ) (hi : i<r) : f (r*(4*p)+i)+f (r*(4*p+1)+i)-f (r*(4*p+2)+i)-f (r*(4*p+3)+i)=2*(q:ℝ) := by
    have hh := root_quarters q p (phase _ hi)
    dsimp only [f,sample]
    rw [show v*(2*(r*(4*p)+i)+1)=q*(4*p)+v*(2*i+1) by simpa using block 0 i,block,block,block,
      hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]; ring
  change dot N (haar (2*r) p) f=_
  rw [haar_dot_shift h,show 2*r=r+r by omega,sum_range_add,sum_range_add (f:=fun i => f ((r+r)*(2*p+1)+i))]
  simp_rw [show (r+r)*(2*p)=r*(4*p) by ring,show (r+r)*(2*p+1)=r*(4*p+2) by ring,
    ←Nat.add_assoc,show r*(4*p)+r=r*(4*p+1) by ring,show r*(4*p+2)+r=r*(4*p+3) by ring]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
  calc ∑ i∈range r, (f (r*(4*p)+i)+f (r*(4*p+1)+i)-(f (r*(4*p+2)+i)+f (r*(4*p+3)+i))) =
       ∑ _i∈range r,2*(q:ℝ) := by
         apply sum_congr rfl; intro i hi; linarith only [score i (mem_range.mp hi)]
       _ = _ := by simp [q]; ring

end Paper.Wavelet
