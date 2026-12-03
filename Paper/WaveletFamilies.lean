import Paper.WaveletIndices
import Paper.WaveletOrthogonal

/-! The two orthogonal test families of the finite dyadic support estimate. -/
noncomputable section
namespace Paper.Wavelet
open Finset

def quarter (D l : ℕ) := 2^(D-l-2)
def half (k l : ℕ) := 2^(k-l-1)

theorem quarter_length {D l : ℕ} (h : l+2≤D) : 4*quarter D l*2^l=2^D := by
  change 2^2*2^(D-l-2)*2^l=_
  rw [←pow_add,←pow_add]; congr 1; omega

theorem half_length {k l : ℕ} (h : l<k) : 2*half k l*2^l=2^k := by
  change 2*2^(k-l-1)*2^l=_
  rw [←pow_succ',←pow_add]; congr 1; omega

private theorem quarter_divides {D l m : ℕ} (hm : m+2≤D) (h : l<m) : 2*quarter D m∣quarter D l := by
  change 2*2^(D-m-2)∣2^(D-l-2)
  rw [←pow_succ']; exact pow_dvd_pow _ (by omega)

private theorem half_divides {k l m : ℕ} (hm : m<k) (h : l<m) : 2*half k m∣half k l := by
  change 2*2^(k-m-1)∣2^(k-l-1)
  rw [←pow_succ']; exact pow_dvd_pow _ (by omega)

theorem quarter_end {D l p : ℕ} (h : l+2≤D) (hp : p<2^l) : quarter D l*(4*p+4)≤2^D := by
  rw [←quarter_length h]
  calc _ = (4*quarter D l)*(p+1) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ hp

theorem half_end {k l p : ℕ} (h : l<k) (hp : p<2^l) : half k l*(2*p+2)≤2^k := by
  rw [←half_length h]
  calc _ = (2*half k l)*(p+1) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ hp

def weight {D : ℕ} (a : Fin D → ℝ) (k : Fin D) := a k / Real.sqrt (2^k.val : ℕ)
def energy {D : ℕ} (a : Fin D → ℝ) (l : ℕ) := ∑ k : Fin D, if l<k.val then (a k)^2 else 0
def tailLength {D : ℕ} (a : Fin D → ℝ) (l : ℕ) := Real.sqrt (energy a l)

theorem tailLength_sq {D : ℕ} (a : Fin D → ℝ) (l : ℕ) : (tailLength a l)^2=energy a l :=
  Real.sq_sqrt (sum_nonneg (fun _ _ => by split <;> positivity))

theorem weight_scale {D : ℕ} (a : Fin D → ℝ) (k : Fin D) (l : ℕ) (h : l<k.val) :
    (weight a k)^2*(2*(half k.val l:ℝ))=(a k)^2/(2^l:ℕ) := by
  unfold weight
  rw [div_pow,Real.sq_sqrt (by positivity)]
  have he : (2:ℝ)*(half k.val l:ℝ)*(2^l:ℕ)=(2^k.val:ℕ) := by exact_mod_cast half_length h
  field_simp; push_cast at *; nlinarith only [congrArg (fun t => (a k)^2*t) he]

def input {D : ℕ} (I : Interval D) := four (quarter D I.1.val) I.2.val
def inputScale {D : ℕ} (I : Interval D) := Real.sqrt (2^I.1.val:ℕ)/Real.sqrt (2^D:ℕ)
def output {D : ℕ} (a : Fin D → ℝ) (I : Interval D) (y : Row D) :=
  if I.1.val<y.1.val then weight a y.1 * haar (half y.1.val I.1.val) I.2.val y.2.val else 0
def outputScale {D : ℕ} (a : Fin D → ℝ) (I : Interval D) :=
  Real.sqrt (2^I.1.val:ℕ)/tailLength a I.1.val

theorem input_dot {D : ℕ} (I J : Interval D) :
    dot (2^D) (input I) (input J)=if I=J then 4*(quarter D I.1.val:ℝ) else 0 := by
  classical
  obtain ⟨l,p⟩ := I; obtain ⟨m,q⟩ := J
  have hl : l.val+2≤D := by omega
  have hm : m.val+2≤D := by omega
  rcases lt_trichotomy l m with lt|eq|lt
  · rw [if_neg (by intro eq; exact lt.ne (congrArg Sigma.fst eq))]
    exact four_dot_finer (quarter_divides hm lt) (quarter_end hl p.isLt)
  · subst m; rw [input,input,four_dot_same (quarter_end hl p.isLt)]
    simp [Fin.val_inj]
  · rw [if_neg (by intro eq; exact lt.ne (congrArg Sigma.fst eq.symm)),dot_comm]
    exact four_dot_finer (quarter_divides hl lt) (quarter_end hm q.isLt)

private theorem output_level_dot {D : ℕ} (a : Fin D → ℝ) (I J : Interval D) (k : Fin D) :
    (∑ j : Fin (2^k.val),output a I ⟨k,j⟩*output a J ⟨k,j⟩)=
      if I=J ∧ I.1.val<k.val then (a k)^2/(2^I.1.val:ℕ) else 0 := by
  classical
  by_cases li : I.1.val<k.val
  · by_cases lj : J.1.val<k.val
    · have raw : (∑ j : Fin (2^k.val),output a I ⟨k,j⟩*output a J ⟨k,j⟩) =
          (weight a k)^2 * dot (2^k.val) (haar (half k.val I.1.val) I.2.val) (haar (half k.val J.1.val) J.2.val) := by
        rw [dot,←Fin.sum_univ_eq_sum_range,mul_sum]; apply sum_congr rfl; intro j _
        simp [output,li,lj]; ring
      rw [raw]
      obtain ⟨l,p⟩ := I; obtain ⟨m,q⟩ := J
      rcases lt_trichotomy l m with lt|eq|lt
      · rw [haar_dot_finer (half_divides lj lt) (half_end li p.isLt),if_neg (fun h => lt.ne (congrArg Sigma.fst h.1)),mul_zero]
      · subst m; rw [haar_dot_same (half_end li p.isLt)]
        by_cases e : p=q
        · subst q; simp [li,weight_scale _ _ _ li]
        · rw [if_neg (by exact fun h => e (Fin.ext h)),if_neg (by simp [e]),mul_zero]
      · rw [dot_comm,haar_dot_finer (half_divides li lt) (half_end lj q.isLt),if_neg (fun h => lt.ne (congrArg Sigma.fst h.1.symm)),mul_zero]
    · have ne : I≠J := fun eq => lj (eq ▸ li)
      simp [output,lj,ne]
  · simp [output,li]

theorem output_dot {D : ℕ} (a : Fin D → ℝ) (I J : Interval D) :
    (∑ y : Row D,output a I y*output a J y)=
      if I=J then energy a I.1.val/(2^I.1.val:ℕ) else 0 := by
  classical
  rw [Fintype.sum_sigma]; simp_rw [output_level_dot]
  by_cases eq : I=J
  · subst J; simp only [true_and,if_true,energy,sum_div]; apply sum_congr rfl; intro k _
    split <;> simp_all
  · simp [eq]

end Paper.Wavelet
