import Paper.WaveletGrid
import Paper.ExactLiftsGeometry

/-! Rectangular orthogonal-family tests, with the last mesh column omitted. -/
noncomputable section
namespace Paper.Wavelet
open Set Finset ExactLifts Matrix
open scoped RealInnerProductSpace

theorem inner_coordinates {I : Type*} [Fintype I] (x y : EuclideanSpace ℝ I) :
    ⟪x,y⟫=∑ i,x i*y i := by simp [PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem trim {n N : ℕ} (h : n≤N) (f : ℕ → ℝ) (hf : ∀ i,n ≤ i → f i=0) :
    cumulative f N=cumulative f n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cumulative,sum_range_add, sum_eq_zero (fun i _ => hf _ (Nat.le_add_right _ i)),add_zero]; rfl

private def extend {n : ℕ} (x : Fin n → ℝ) (i : ℕ) := if h : i<n then x ⟨i,h⟩ else 0

private theorem padded {n N : ℕ} (h : n≤N) (x : Fin n → ℝ) (f : ℕ → ℝ) :
    (∑ j : Fin N,f j.val*extend x j.val)=∑ j : Fin n,f j.val*x j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f j*extend x j) N]; change cumulative (fun i => f i*extend x i) N=_
  rw [trim h _ (fun _ hn => by simp [extend,not_lt.mpr hn]),cumulative,←Fin.sum_univ_eq_sum_range]
  simp [extend]

def cross {A B : Type*} [Fintype A] (h : A → ℕ → ℝ) (v : A → B → ℝ) (y : B) (j : ℕ) :=
  ∑ i,h i j*v i y

/-- A contraction from two orthogonal families. The output vectors may have norm
zero, which avoids a subtype for levels whose amplitude vanishes. -/
theorem cross_contraction {A B : Type*} [Fintype A] [Fintype B] {n N : ℕ} (inc : n≤N)
    (e : B ≃ Fin n) (h : A → ℕ → ℝ) (v : A → B → ℝ)
    (hi : Orthonormal ℝ (fun i => (WithLp.toLp 2 (fun j : Fin N => h i j.val) : EuclideanSpace ℝ (Fin N))))
    (vo : ∀ i j : A,i≠j → ∑ y : B,v i y*v j y=0)
    (vn : ∀ i : A,∑ y : B,(v i y)^2≤1) :
    contraction (fun y (j : Fin n) => cross h v (e.symm y) j.val) 1 := by
  classical
  intro x
  let X : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun j => extend x j.val)
  let b (i : A) := ∑ j : Fin n,h i j.val*x j
  have bessel : (∑ i,(b i)^2) ≤ ∑ j,(x j)^2 := by
    have bs := hi.sum_inner_products_le (s:=univ) X
    have eq (i : A) : ⟪(WithLp.toLp 2 (fun j : Fin N => h i j.val) : EuclideanSpace ℝ (Fin N)),X⟫=b i := by
      rw [inner_coordinates]; exact padded inc x _
    simp only [eq,Real.norm_eq_abs,sq_abs] at bs
    rw [EuclideanSpace.real_norm_sq_eq] at bs
    apply bs.trans_eq
    change (∑ j : Fin N,(extend x j.val)^2)=_
    simp_rw [pow_two]; rw [padded inc x (extend x)]; simp [extend]
  have action (y : Fin n) :
      ((fun y j => cross h v (e.symm y) j.val : Mat n n)*ᵥx) y=∑ i,b i*v i (e.symm y) := by
    change (∑ j : Fin n,(∑ i,h i j.val*v i (e.symm y))*x j)=_
    simp_rw [sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro i _; rw [show b i=∑ j : Fin n,h i j.val*x j from rfl,sum_mul]
    apply sum_congr rfl; intro j _; ring
  simp_rw [action]
  rw [show (∑ y : Fin n,(∑ i,b i*v i (e.symm y))^2)=∑ y : B,(∑ i,b i*v i y)^2 by
    exact e.symm.sum_comp (fun y : B => (∑ i,b i*v i y)^2)]
  simp only [one_pow,one_mul]
  apply le_trans _ bessel
  calc ∑ y : B,(∑ i,b i*v i y)^2 = ∑ i, ∑ j, (b i*b j)*(∑ y : B,v i y*v j y) := by
         simp only [pow_two,mul_sum,sum_mul]
         rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
         apply sum_congr rfl; intro j _; apply sum_congr rfl; intro y _; ring
       _ = ∑ i,(b i)^2*(∑ y : B,(v i y)^2) := by
         apply sum_congr rfl; intro i _
         rw [sum_eq_single i]
         · simp [pow_two]
         · intro j _ hj; rw [vo i j hj.symm,mul_zero]
         · simp
       _ ≤ _ := sum_le_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_left (vn i) (sq_nonneg (b i)))

end Paper.Wavelet
