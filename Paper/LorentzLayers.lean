import Paper.LorentzPrefix
import Paper.GaussianClipBlocks
/-! The L² norm of each normalized initial segment in the fourth-moment estimate. -/
noncomputable section
namespace Paper.Lorentz
open MeasureTheory Finset Real
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

def prefixLength (t : Fin n) (Z : Fin n → Ω → ℝ) (ω : Ω) :=
  √(∑ i, if i≤t then (Z i ω)^2 else 0)

theorem prefixLength_L2 (t : Fin n) (Z : Fin n → Ω → ℝ) (hZ : ∀ i, MemLp (Z i) 2 μ)
    (unit : ∀ i, lpNorm (Z i) 2 μ≤1) :
    MemLp (prefixLength t Z) 2 μ ∧ lpNorm (prefixLength t Z) 2 μ≤√((t.val:ℝ)+1) := by
  let F := fun i : Fin n => fun ω => if i≤t then (Z i ω)^2 else 0
  have int (i) : Integrable (F i) μ := by
    by_cases h : i≤t
    · simpa [F,h] using (hZ i).integrable_sq
    · simp [F,h]
  have pos (ω) : 0≤∑ i, F i ω := sum_nonneg (fun i _ => by dsimp [F]; split_ifs <;> positivity)
  have sq (ω) : (prefixLength t Z ω)^2=∑ i, F i ω := Real.sq_sqrt (pos ω)
  have hm : AEStronglyMeasurable (prefixLength t Z) μ := by
    exact (Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (int i).aestronglyMeasurable)))
  have m : MemLp (prefixLength t Z) 2 μ := (memLp_two_iff_integrable_sq hm).mpr (by
    simp_rw [sq]; exact integrable_finsetSum _ (fun i _ => int i))
  refine ⟨m,?_⟩
  rw [Paper.GaussianClip.lpNorm_two hm]; simp_rw [sq]; rw [integral_finsetSum _ (fun i _ => int i)]
  apply Real.sqrt_le_sqrt
  have bound (i : Fin n) : ∫ x, F i x ∂μ ≤ if i≤t then 1 else 0 := by
    by_cases h : i≤t
    · simp only [F,h,if_true]
      have hu := unit i
      rw [Paper.GaussianClip.lpNorm_two (hZ i).aestronglyMeasurable] at hu
      simpa using (Real.sqrt_le_iff.mp hu).2
    · simp [F,h]
  calc _ ≤ ∑ i : Fin n, if i≤t then 1 else 0 := sum_le_sum (fun i _ => bound i)
       _ = _ := by rw [sum_prefix t (fun _ => 1)]; simp

private theorem tail_sum (f : ℕ → ℝ) (m n : ℕ) :
    ∑ j∈range n, (if m≤j then f j-f (j+1) else 0) = if m≤n then f m-f n else 0 := by
  induction n with
  | zero => by_cases h : m=0 <;> simp [h]
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : m≤n
    · simp [h,h.trans (Nat.le_succ _)]
    · by_cases he : m=n+1
      · simp [he]
      · simp [h,show ¬m≤n+1 by omega]

/-- Layer decomposition of a nonnegative decreasing list, with the original
total weight exactly preserved under prefix summation. -/
theorem decreasing_layers (a : Fin n → ℝ) (ha : Antitone a) (hap : ∀ i, 0≤a i) :
    ∃ d : Fin n → ℝ, (∀ t, 0≤d t) ∧
      (∀ i, ∑ t, (if i≤t then d t else 0)=a i) ∧ ∑ t, d t*W t=∑ i, weight i.val*a i := by
  let f := fun j : ℕ => if h : j<n then a ⟨j,h⟩ else 0
  let d := fun t : Fin n => f t.val-f (t.val+1)
  have nn (t : Fin n) : 0≤d t := by
    dsimp [d,f]; rw [if_pos t.isLt]
    split_ifs with h
    · exact sub_nonneg.mpr (ha (show t≤(⟨t.val+1,h⟩ : Fin n) by change t.val≤t.val+1; omega))
    · simpa using hap t
  have layer (i : Fin n) : ∑ t, (if i≤t then d t else 0)=a i := by
    have eq := tail_sum f i.val n
    rw [←Fin.sum_univ_eq_sum_range] at eq
    simpa [f,d,i.isLt,i.isLt.le] using eq
  refine ⟨d,nn,layer,?_⟩
  simp only [W,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [←layer i,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t _
  by_cases h : i≤t <;> simp [h,mul_comm]

theorem layers_phi (a d : Fin n → ℝ) (hd : ∀ t, 0≤d t)
    (ha : ∀ i, ∑ t, (if i≤t then d t else 0)=a i) (z : Fin n → ℝ) :
    phi (fun i => a i*z i) ≤ ∑ t, d t*phi (firstCoords t z) := by
  apply phi_le; intro σ
  have eq (i) : weight i.val*(a (σ i)*z (σ i)) =
      ∑ t, d t*(weight i.val*firstCoords t z (σ i)) := by
    rw [←ha,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    by_cases h : σ i≤t <;> simp [firstCoords,h]; ring
  simp_rw [eq]; rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro t _
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_phi _ _) (hd t)
end Paper.Lorentz

