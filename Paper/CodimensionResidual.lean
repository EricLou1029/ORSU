import Paper.CodimensionClipping

/-! Coordinate bounds on Gaussian clipping residuals in dual functionals and weighted Hilbert norms. -/
noncomputable section
namespace Paper.Codimension
open Set ScalarPrice Target MeasureTheory
open scoped RealInnerProductSpace
variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem coord_expansion (x : Space n) : ∑ i, x i • EuclideanSpace.basisFun (Fin n) ℝ i = x := by
  simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' x

theorem functional_expansion (φ : Space n →L[ℝ] ℝ) (x : Space n) :
    φ x = ∑ i, φ (EuclideanSpace.basisFun (Fin n) ℝ i)*x i := by
  calc
    _ = φ (∑ i, x i • EuclideanSpace.basisFun (Fin n) ℝ i) := congrArg φ (coord_expansion x).symm
    _ = _ := by simp [map_sum,mul_comm]

theorem coordinate_memLp {R : Ω → Space n} (h : ∀ i, MemLp (fun x => (R x) i) 2 μ) : MemLp R 2 μ := by
  have hv (i : Fin n) : MemLp (fun x => (R x) i • EuclideanSpace.basisFun (Fin n) ℝ i) 2 μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ _).comp_memLp' (h i)
  have eq : R=∑ i, (fun x => (R x) i • EuclideanSpace.basisFun (Fin n) ℝ i) := by
    funext x; rw [Finset.sum_apply,coord_expansion]
  rw [eq]
  exact memLp_finsetSum' _ (fun i _ => hv i)

theorem functional_residual {R : Ω → Space n} (hR : ∀ i, MemLp (fun x => (R x) i) 2 μ)
    {σ : Space n} {ζ : ℝ} (hζ : 0 ≤ ζ) (hσ : ∀ i, 0 ≤ σ i)
    (h : ∀ i, lpNorm (fun x => (R x) i) 2 μ ≤ ζ*σ i)
    {C : Set (Space n)} (hm : σ ∈ C) (solid : ∀ x ∈ C, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) → y ∈ C)
    (φ : Space n →L[ℝ] ℝ) (hφ : ∀ x ∈ C, |φ x| ≤ 1) :
    lpNorm (fun x => φ (R x)) 2 μ ≤ ζ := by
  let c := fun i => φ (EuclideanSpace.basisFun (Fin n) ℝ i)
  let z : Space n := WithLp.toLp 2 (fun i => if 0 ≤ c i then σ i else -σ i)
  have hz : z ∈ C := solid _ hm _ (fun i => by change |if 0≤c i then σ i else -σ i| ≤ |σ i|; split <;> simp)
  have sum : ∑ i, |c i| *σ i ≤ 1 := by
    have eq : φ z=∑ i, |c i| *σ i := by
      rw [functional_expansion]
      apply Finset.sum_congr rfl
      intro i _
      change c i*(if 0≤c i then σ i else -σ i)=_
      split <;> rename_i hh
      · rw [abs_of_nonneg hh]
      · rw [abs_of_neg (lt_of_not_ge hh)]; ring
    rw [←eq]
    exact (le_abs_self _).trans (hφ z hz)
  let f := fun i (x : Ω) => (R x) i
  have eq : (fun x => φ (R x))=∑ i,c i • f i := by
    funext x
    rw [Finset.sum_apply,functional_expansion]
    rfl
  rw [eq]
  apply (lpNorm_sum_le (fun i _ => (hR i).const_smul (c i)) (by norm_num)).trans
  calc
    ∑ i, lpNorm (c i • f i) 2 μ ≤ ∑ i, |c i| *(ζ*σ i) := by
      apply Finset.sum_le_sum; intro i _
      rw [lpNorm_const_smul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ = ζ*∑ i, |c i| *σ i := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ ζ := by simpa using mul_le_mul_of_nonneg_left sum hζ

theorem weighted_residual {R : Ω → Space n} (hR : ∀ i, MemLp (fun x => (R x) i) 2 μ)
    (A : Space n →L[ℝ] Space p) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (en : ∀ x, ‖A x‖^2 ≤ ∑ i,w i*(x i)^2)
    {β ζ : ℝ} (hb : 0 ≤ β) (hz : 0 ≤ ζ) {σ : Space n}
    (hσ : ∑ i,w i*(σ i)^2 ≤ β^2)
    (h : ∀ i, (∫ x,((R x) i)^2 ∂μ) ≤ ζ^2*(σ i)^2) :
    lpNorm (fun x => A (R x)) 2 μ ≤ β*ζ := by
  have hi := (A.comp_memLp' (coordinate_memLp hR)).norm.integrable_sq
  have hi' (i : Fin n) := (hR i).integrable_sq.const_mul (w i)
  rw [lpNorm_two (f := fun x => A (R x)) (A.comp_memLp' (coordinate_memLp hR)).aestronglyMeasurable]
  apply (Real.sqrt_le_iff.mpr ⟨mul_nonneg hb hz,?_⟩)
  apply (integral_mono hi (integrable_finsetSum _ (fun i _ => hi' i)) (fun x => en (R x))).trans
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  simp_rw [integral_const_mul]
  calc _ ≤ ∑ i,w i*(ζ^2*(σ i)^2) := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
       _ = ζ^2*∑ i,w i*(σ i)^2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
       _ ≤ _ := by simpa [mul_pow,mul_comm] using mul_le_mul_of_nonneg_left hσ (sq_nonneg ζ)
end Paper.Codimension
