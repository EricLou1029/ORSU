import Paper.NestedRows
import Paper.TriangularLower

/-! Euclidean coordinates and contractions for compression by finite row and
column blocks, allowing zero vectors and unused column levels. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts Matrix Set
variable {s r k n : ℕ}

def radii (p : Fin n → ℕ) (x : Vec n) (t : Fin k) : ℝ :=
  Real.sqrt (∑ i, if p i=t.val then (x i)^2 else 0)

theorem radii_sq (p : Fin n → ℕ) (x : Vec n) (t : Fin k) :
    radii p x t ^2 = ∑ i, if p i=t.val then (x i)^2 else 0 := by
  apply Real.sq_sqrt; apply Finset.sum_nonneg; intro i _; split_ifs <;> positivity

theorem radii_energy_le (p : Fin n → ℕ) (x : Vec n) :
    ∑ t : Fin k, (radii p x t)^2 ≤ ∑ i, (x i)^2 := by
  simp_rw [radii_sq]; rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro i _
  by_cases h : p i<k
  · let t : Fin k := ⟨p i,h⟩
    have ht (j : Fin k) : p i=j.val ↔ t=j := by simp [t,Fin.ext_iff]
    simp [ht]
  · have hh (t : Fin k) : p i≠t.val := by have := t.isLt; omega
    simp [hh,sq_nonneg]

def blockMatrix (p : Fin n → ℕ) (w : Vec n) : Mat n k :=
  fun i t => if p i=t.val then w i else 0

theorem block_action (p : Fin n → ℕ) (w : Vec n) (x : Vec k) (i : Fin n) :
    (blockMatrix p w*ᵥx) i=if h : p i<k then w i*x ⟨p i,h⟩ else 0 := by
  by_cases h : p i<k
  · let t : Fin k := ⟨p i,h⟩
    have ht (j : Fin k) : p i=j.val ↔ t=j := by simp [t,Fin.ext_iff]
    simp [mulVec,dotProduct,blockMatrix,ht,h,t]
  · have hh (t : Fin k) : p i≠t.val := by have := t.isLt; omega
    simp [mulVec,dotProduct,blockMatrix,hh,h]

theorem block_contraction (p : Fin n → ℕ) (w : Vec n)
    (hw : ∀ t : Fin k, (∑ i, if p i=t.val then (w i)^2 else 0)≤1) :
    contraction (blockMatrix p w : Mat n k) 1 := by
  intro x
  have eq (i : Fin n) : ((blockMatrix p w*ᵥx) i)^2 =
      ∑ t : Fin k, (if p i=t.val then (w i)^2 else 0)*(x t)^2 := by
    by_cases h : p i<k
    · let t : Fin k := ⟨p i,h⟩
      have ht (j : Fin k) : p i=j.val ↔ t=j := by simp [t,Fin.ext_iff]
      simp [block_action,h,ht,ite_mul,mul_pow,t]
    · have hh (t : Fin k) : p i≠t.val := by have := t.isLt; omega
      simp [block_action,h,hh]
  simp only [one_pow,one_mul,eq]; rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro t _
  rw [←Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right (hw t) (sq_nonneg (x t))

def directions (p : Fin n → ℕ) (x : Vec n) (i : Fin n) : ℝ :=
  if h : p i<k then x i/radii p x (⟨p i,h⟩ : Fin k) else 0

theorem block_dir {p : Fin n → ℕ} (x : Vec n) (t : Fin k) :
    ∑ i, (if p i=t.val then (directions (k:=k) p x i)^2 else 0) ≤ 1 := by
  have eq (i : Fin n) : (if p i=t.val then (directions (k:=k) p x i)^2 else 0) =
      (if p i=t.val then (x i)^2 else 0)/(radii p x t)^2 := by
    by_cases h : p i=t.val
    · simp [directions,h,t.isLt,div_pow]
    · simp [h]
  simp_rw [eq]; rw [←Finset.sum_div,←radii_sq]
  by_cases h : radii p x t=0
  · simp [h]
  · simp [h]

theorem coordinate_zero {p : Fin n → ℕ} {x : Vec n} {i : Fin n} {t : Fin k} (h : p i=t.val)
    (hz : radii p x t=0) : x i=0 := by
  have eq := radii_sq p x t
  rw [hz,zero_pow (by decide)] at eq
  have bound := Finset.single_le_sum (f:=fun i => if p i=t.val then (x i)^2 else 0)
    (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  rw [if_pos h,←eq] at bound; nlinarith

theorem block_restore (p : Fin n → ℕ) (x : Vec n) (i) (hi : p i<k) :
    (blockMatrix (k:=k) p (directions (k:=k) p x)*ᵥradii p x) i=x i := by
  rw [block_action,dif_pos hi]; simp only [directions,dif_pos hi]
  by_cases h : radii p x (⟨p i,hi⟩ : Fin k)=0
  · simp [h,coordinate_zero (p:=p) (x:=x) (i:=i) (t:=⟨p i,hi⟩) rfl h]
  · exact div_mul_cancel₀ _ h

theorem block_project (p : Fin n → ℕ) (x : Vec n) :
    (blockMatrix (k:=k) p (directions (k:=k) p x))ᵀ*ᵥx = radii p x := by
  funext t
  have eq (i : Fin n) : (blockMatrix (k:=k) p (directions (k:=k) p x))ᵀ t i*x i =
    (if p i=t.val then (x i)^2 else 0)/radii p x t := by
    by_cases h : p i=t.val
    · simp [blockMatrix,directions,h,t.isLt]; ring
    · simp [blockMatrix,h]
  change (∑ i : Fin n, (blockMatrix (k:=k) p (directions (k:=k) p x))ᵀ t i*x i)=radii p x t
  simp_rw [eq]; rw [←Finset.sum_div,←radii_sq]
  by_cases h : radii p x t=0
  · simp [h]
  · field_simp [h]

theorem contraction_mul {p q d : ℕ} {U : Mat p q} {V : Mat q d}
    (hU : contraction U 1) (hV : contraction V 1) : contraction (U*V) 1 := by
  intro x
  rw [←Matrix.mulVec_mulVec]
  simpa using (by simpa using hU (V*ᵥx) : ∑ i, ((U*ᵥ(V*ᵥx)) i)^2≤∑ i, ((V*ᵥx) i)^2).trans
    (by simpa using hV x)

theorem contraction_transpose {U : Mat s r} (hU : contraction U 1) : contraction Uᵀ 1 := by
  apply (contraction_iff_opNorm _ zero_le_one).mpr
  have eq : Uᵀ=Uᴴ := by ext; simp
  rw [eq,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_toContinuousLinearMap]
  simpa using (contraction_iff_opNorm _ zero_le_one).mp hU
end Paper.Threshold


