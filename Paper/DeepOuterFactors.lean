import Paper.JointOuterCoordinates
import Paper.ExactLiftsStatement

/-! Deep tail coordinates embedded by zero in the discarded nominal coordinates. -/
noncomputable section
namespace Paper.DeepOuter
open ScalarPrice ExactLifts JointOuter PaperGeometry Matrix Set
open scoped RealInnerProductSpace Pointwise
variable {n r s : ℕ}

/-- Orthogonal deep-row restriction followed by its zero extension. -/
def mask (b : Vec s) (θ : ℝ) (u : Vec s) : Vec s := fun j => if b j<θ then u j else 0

/-- The manuscript's reciprocal-gap matrix with additional zero shallow rows. -/
def symbol (a : Vec r) (b : Vec s) (θ : ℝ) : Mat s r :=
  fun j i => if b j<θ then (a i-b j)⁻¹ else 0

/-- The body of equation (7.7), with all shallow rows left unconstrained. -/
def body (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (a : Vec r) (b : Vec s) (θ δ M : ℝ) : Set (Space n) :=
  {x | ‖x‖≤M ∧ mask b θ (e x).snd.ofLp∈factors (symbol a b θ) (2*δ) M}

theorem mem_body_iff_schur (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (a : Vec r) (b : Vec s) (θ : ℝ) {δ M : ℝ} (hd : 0<δ) (hm : 0<M) (x : Space n) :
    x∈body e a b θ δ M ↔ ‖x‖≤M ∧ mask b θ (e x).snd.ofLp∈(2*δ*M) • schurBody (symbol a b θ) := by
  rw [schurBody_eq_factors,dilate_eq_factors _ (by positivity) hm]; rfl

theorem mask_contraction {Y : Mat s r} {ρ : ℝ} (hY : contraction Y ρ) (b : Vec s) (θ : ℝ) :
    contraction (fun j i => if b j<θ then Y j i else 0) ρ := by
  intro c
  apply le_trans _ (hY c)
  apply Finset.sum_le_sum; intro j _
  by_cases h : b j<θ
  · simp [mulVec,dotProduct,h]
  · simp [mulVec,dotProduct,h,sq_nonneg]

theorem opBody_subset_body (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (a : Vec r) (b : Vec s) (θ : ℝ) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M)
    (gap : ∀ j, b j<θ → ∀ i, b j<a i) :
    opBody e (coordDiag a) (coordDiag b) δ M ⊆ body e a b θ δ M := by
  intro x hx
  obtain ⟨hx,W,c,_,hres,hc,hz⟩ := (opBody_iff_tailFactors e a b hd hm x).mp hx
  refine ⟨hx,JointOuter.residual (gapMatrix a b) W,c,hres,hc,?_⟩
  intro j
  by_cases h : b j<θ
  · simp only [symbol,h,if_true,mask,JointOuter.residual,hadamard_apply,gapMatrix]
    rw [←congrFun hz j]
    change _=∑ i, W j i*c i
    apply Finset.sum_congr rfl; intro i _
    field_simp [(sub_pos.mpr (gap j h i)).ne']
  · simp [symbol,h,mask]

/-- Weighted factor witness gives a graph operator whose Sylvester JointOuter.residual
has at most the original budget, and whose range is supported on deep rows. -/
theorem realize_tail (a : Vec r) (b : Vec s) (θ : ℝ) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M)
    (gap : ∀ j, b j<θ → ∀ i, b j<a i) {z : Vec s}
    (hz : z∈factors (symbol a b θ) (2*δ) M) :
    ∃ (X : Space r →L[ℝ] Space s) (c : Space r), ‖c‖≤M ∧
      ‖X.comp (coordDiag a)-(coordDiag b).comp X‖≤2*δ ∧
      (X c).ofLp=z ∧ ∀ u j, θ≤b j → (X u) j=0 := by
  obtain ⟨Y,d,hY,hd',he⟩ := hz
  let W := (symbol a b θ).hadamard Y
  let X := action W
  have residual_id : JointOuter.residual (gapMatrix a b) W = fun j i => if b j<θ then Y j i else 0 := by
    ext j i
    by_cases h : b j<θ
    · simp only [JointOuter.residual,hadamard_apply,gapMatrix,W,symbol,h,if_true]
      field_simp [(sub_pos.mpr (gap j h i)).ne']
    · simp [JointOuter.residual,W,symbol,h]
  refine ⟨X,WithLp.toLp 2 d,?_,?_,funext he,?_⟩
  · apply le_of_sq_le_sq _ hm; rw [EuclideanSpace.real_norm_sq_eq]; exact hd'
  · change ‖(action W).comp (coordDiag a)-(coordDiag b).comp (action W)‖≤_
    rw [←residual_action,residual_id]
    exact (contraction_iff_opNorm _ (by positivity)).mp (mask_contraction hY b θ)
  · intro u j hj
    simp [X,action_coord,mulVec,dotProduct,W,symbol,not_lt.mpr hj]

end Paper.DeepOuter


