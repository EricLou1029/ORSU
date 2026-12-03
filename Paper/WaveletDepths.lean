import Paper.WaveletFamilies

/-! The disjoint blocks of depths used by the cube projection in Section 11. -/
noncomputable section
namespace Paper.Wavelet
open Finset
def blockWidth (j : ℕ) := 128*2^j
def stages (d : ℕ) := blockWidth d

theorem width_pos (j : ℕ) : 0<blockWidth j := by unfold blockWidth; positivity
theorem width_step {j l : ℕ} (h : j<l) : 2*blockWidth j≤blockWidth l := by
  have le := Nat.pow_le_pow_right (show 0<2 by decide) h
  change 2* (128*2^j)≤128*2^l
  rw [show 2*(128*2^j)=128*2^(j+1) by rw [pow_succ]; ring]
  exact Nat.mul_le_mul_left _ le
def chosenLevel {d : ℕ} (j : Fin d) : Fin (stages d) :=
  ⟨2*blockWidth j.val-1,by have := width_step j.isLt; have := width_pos j.val; dsimp [stages]; omega⟩
theorem chosen_inj {d : ℕ} : Function.Injective (chosenLevel (d:=d)) := by
  have inc : StrictMono (chosenLevel (d:=d)) := by
    intro i j lt
    have := width_step (show i.val<j.val from lt)
    have := width_pos i.val; change 2*blockWidth i.val-1<2*blockWidth j.val-1; omega
  exact inc.injective
def denom {d : ℕ} (j : Fin d) : ℝ := (2*blockWidth j.val : ℕ)
theorem denom_ge {d : ℕ} (j : Fin d) : 256≤denom j := by
  have h : 0<2^j.val := by positivity
  unfold denom blockWidth; exact_mod_cast (show 256≤2*(128*2^j.val) by omega)
theorem denom_pos {d : ℕ} (j : Fin d) : 0<denom j := lt_of_lt_of_le (by norm_num) (denom_ge j)

def blockDepth {d : ℕ} (y : Σ j : Fin d,Fin (blockWidth j.val)) : Fin (stages d-1) :=
  ⟨blockWidth y.1.val-1+y.2.val,by
    have s := width_step y.1.isLt; have h := y.2.isLt; have := width_pos y.1.val
    dsimp [stages]; omega⟩

theorem depth_before {d : ℕ} (y : Σ j : Fin d,Fin (blockWidth j.val)) :
    (blockDepth y).val<(chosenLevel y.1).val := by
  have := width_pos y.1.val; have := y.2.isLt; dsimp [blockDepth,chosenLevel]; omega

def depthEmbedding (d : ℕ) : (Σ j : Fin d,Fin (blockWidth j.val)) ↪ Fin (stages d-1) := by
  refine ⟨blockDepth,?_⟩
  rintro ⟨j,t⟩ ⟨l,s⟩ eq
  have h := congrArg Fin.val eq
  change blockWidth j.val-1+t.val=blockWidth l.val-1+s.val at h
  have tj := t.isLt; have sl := s.isLt; have pj := width_pos j.val; have pl := width_pos l.val
  have jl : j=l := by
    rcases lt_trichotomy j.val l.val with lt|eq|lt
    · have := width_step lt; omega
    · exact Fin.ext eq
    · have := width_step lt; omega
  subst l; have ts : t=s := Fin.ext (by omega); subst s; rfl

def profileCoeffs {d : ℕ} (b : Fin d → ℝ) (k : Fin (stages d)) :=
  ∑ j : Fin d, if chosenLevel j=k then b j/denom j else 0

theorem profile_at {d : ℕ} (b : Fin d → ℝ) (j : Fin d) :
    profileCoeffs b (chosenLevel j)=b j/denom j := by
  simp [profileCoeffs,chosen_inj.eq_iff]

theorem depth_term {d : ℕ} (b : Fin d → ℝ) (y : Σ j : Fin d,Fin (blockWidth j.val)) :
    |b y.1|/denom y.1≤tailLength (profileCoeffs b) (blockDepth y).val := by
  rw [←abs_of_pos (denom_pos y.1),←abs_div]
  apply Real.le_sqrt_of_sq_le
  unfold energy
  apply le_trans _ (single_le_sum (f:=fun k : Fin (stages d) => if (blockDepth y).val<k.val then (profileCoeffs b k)^2 else 0)
    (fun k _ => by split <;> positivity) (mem_univ (chosenLevel y.1)))
  rw [if_pos (depth_before y),profile_at,sq_abs]

theorem profile_lower {d : ℕ} (b : Fin d → ℝ) :
    (∑ j,|b j|)/16≤(1/8:ℝ)*(∑ l : Fin (stages d-1),tailLength (profileCoeffs b) l.val) := by
  classical
  let e := depthEmbedding d
  have collect : (∑ j,|b j|)/2=∑ y : Σ j : Fin d,Fin (blockWidth j.val), |b y.1|/denom y.1 := by
    rw [Fintype.sum_sigma,Finset.sum_div]
    apply sum_congr rfl; intro j _
    change _=∑ _ : Fin (blockWidth j.val), |b j|/denom j
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have := width_pos j.val
    unfold denom; push_cast; field_simp
  have le : (∑ j,|b j|)/2≤∑ l : Fin (stages d-1),tailLength (profileCoeffs b) l.val := by
    rw [collect]
    apply (sum_le_sum (fun y _ => depth_term b y)).trans
    change (∑ y,tailLength (profileCoeffs b) (e y).val)≤_
    rw [←sum_map (f:=fun l : Fin (stages d-1) => tailLength (profileCoeffs b) l.val) univ e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Real.sqrt_nonneg _)
  linarith

end Paper.Wavelet
