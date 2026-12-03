import Paper.NestedRows
import Paper.TriangularLower

/-! Sharp upper and lower multiplier bounds in terms of the number of row levels. -/
noncomputable section
namespace Paper.Threshold
open Finset Matrix ExactLifts JointOuter ScalarPrice Sylvester
open scoped RealInnerProductSpace
variable {s r k : ℕ}

private theorem basis_entry (W : Mat s r) (i : Fin s) (j : Fin r) :
    ⟪EuclideanSpace.basisFun (Fin s) ℝ i, action W (EuclideanSpace.basisFun (Fin r) ℝ j)⟫ =
      W i j := by
  simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  change _ * (W *ᵥ Pi.single j 1) i = _
  simp [Matrix.mulVec_single,Matrix.col]

theorem nested_upper {D : Mat s r} (c : ChainCodes D k) : ‖schurMultiplier D‖ ≤ beta k := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (beta_nonneg _)
  intro F
  let b := EuclideanSpace.basisFun (Fin s) ℝ
  let a := EuclideanSpace.basisFun (Fin r) ℝ
  let u := fun j => prefixLeft ((c.row j).val+1)
  let v := fun i => prefixRight (c.col i)
  have eq : schurMultiplier D F = factoredMap b a k u v F := by
    apply entry_ext b a
    intro j i
    rw [factored_entry]
    change ⟪b j, action (D.hadamard (entries F)) (a i)⟫ = _
    rw [basis_entry,hadamard_apply,←basis_entry (entries F) j i,action_entries]
    change D j i * _ = (∑ t ∈ Finset.range k, prefixLeft ((c.row j).val+1) t * prefixRight (c.col i) t)*_
    rw [prefix_factor (c.row j).isLt,c.pattern]; simp only [Nat.lt_succ_iff]; rfl
  rw [eq]
  exact factored_bound b a k u v F (beta_nonneg _)
    (fun j => prefixLeft_sq (c.row j).isLt) (fun i => prefixRight_sq (c.col i) k)

/-- Embed a coordinate vector by putting zero in each omitted coordinate. -/
def pad {n m : ℕ} (e : Fin n ↪ Fin m) (x : Vec n) : Vec m :=
  Function.extend e x (fun _ => 0)

theorem pad_in {n m} (e : Fin n ↪ Fin m) (x : Vec n) (j) : pad e x (e j) = x j :=
  e.injective.extend_apply .. 

theorem pad_out {n m} (e : Fin n ↪ Fin m) (x : Vec n) {j} (h : ¬∃ i, e i=j) :
    pad e x j=0 := Function.extend_apply' _ _ _ h

private theorem sum_image_formula {n m} (e : Fin n ↪ Fin m) (f : Fin m → ℝ)
    (zero : ∀ j, (¬∃ i, e i=j) → f j=0) : ∑ j, f j = ∑ i, f (e i) := by
  classical
  calc _ = ∑ j ∈ univ.image e, f j := by
          refine (sum_subset (subset_univ _) (fun j _ hj => zero j ?_)).symm
          simpa using hj
       _ = _ := sum_image (fun _ _ _ _ he => e.injective he)

private theorem sq_pad {n m} (e : Fin n ↪ Fin m) (x : Vec n) :
    ∑ j, (pad e x j)^2 = ∑ j, (x j)^2 := by
  rw [sum_image_formula e _ (fun j h => by simp [pad_out e x h])]
  simp only [pad_in]

private theorem restrict_sq {n m} (e : Fin n ↪ Fin m) (x : Vec m) :
    ∑ i, (x (e i))^2 ≤ ∑ j, (x j)^2 := by
  classical
  calc _ = ∑ j ∈ univ.image e, (x j)^2 := (sum_image (fun _ _ _ _ he => e.injective he)).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private def inflate (R : Fin k ↪ Fin s) (C : Fin k ↪ Fin r) (Y : Mat k k) : Mat s r :=
  fun j i => pad R (fun t => pad C (Y t) i) j

private theorem inflate_action (R : Fin k ↪ Fin s) (C : Fin k ↪ Fin r) (Y : Mat k k) (x : Vec r) :
    inflate R C Y *ᵥ x = pad R (Y *ᵥ (fun t => x (C t))) := by
  funext j
  by_cases hj : ∃ l, R l=j
  · obtain ⟨l,rfl⟩ := hj
    simp only [inflate,mulVec,dotProduct,pad_in]
    rw [sum_image_formula C _ (fun i h => by simp [pad_out C (Y l) h])]
    simp only [pad_in]
  · simp [inflate,mulVec,dotProduct,pad_out R _ hj]

theorem submatrix_lower {D : Mat s r} (R : Fin k ↪ Fin s) (C : Fin k ↪ Fin r)
    (small : ∀ j i, D (R j) (C i) = TriangularLower.mask k j i) (hk : 0<k) :
    Sylvester.harmonicSum k/Real.pi ≤ ‖schurMultiplier D‖ := by
  apply TriangularLower.harmonic_le_triangular hk (norm_nonneg (schurMultiplier D))
  intro Y hY
  let W := inflate R C Y
  have hW : contraction W 1 := by
    intro x
    rw [show W *ᵥ x = _ from inflate_action R C Y x,sq_pad]
    have hy := hY (fun t => x (C t))
    simp only [one_pow,one_mul] at hy ⊢
    exact hy.trans (restrict_sq C x)
  have nw : ‖action W‖≤1 := (contraction_iff_opNorm _ zero_le_one).mp hW
  have nb := (schurMultiplier D).le_opNorm (action W)
  rw [schur_action] at nb
  have nb' := mul_le_mul_of_nonneg_left nw (norm_nonneg (schurMultiplier D))
  rw [mul_one] at nb'
  have hw' : contraction (D.hadamard W) ‖schurMultiplier D‖ :=
    (contraction_iff_opNorm _ (norm_nonneg _)).mpr (nb.trans nb')
  intro x
  have q := hw' (pad C x)
  rw [sq_pad] at q
  have coord j : ((D.hadamard W)*ᵥ pad C x) (R j) = ((TriangularLower.mask k).hadamard Y *ᵥ x) j := by
    simp only [mulVec,dotProduct,hadamard_apply,W,inflate,pad_in]
    rw [sum_image_formula C _ (fun i h => by simp [pad_out C x h])]
    simp only [pad_in,small]
  have hh := restrict_sq R ((D.hadamard W)*ᵥ pad C x)
  simp only [coord] at hh
  exact hh.trans q

theorem nested_lower {D : Mat s r} (c : ChainCodes D k) (hk : 0<k) :
    harmonicSum k/Real.pi ≤ ‖schurMultiplier D‖ := by
  let R : Fin k ↪ Fin s := ⟨fun t => (c.rows t).choose,fun m n h => by
    simpa only [(c.rows _).choose_spec] using congrArg c.row h⟩
  let C : Fin k ↪ Fin r := ⟨fun t => (c.cols t).choose,fun m n h => Fin.ext (by
    simpa only [(c.cols _).choose_spec] using congrArg c.col h)⟩
  apply submatrix_lower R C _ hk
  intro j i
  change D ((c.rows j).choose) ((c.cols i).choose) = _
  rw [c.pattern,(c.rows j).choose_spec,(c.cols i).choose_spec]
  rfl

/-- Restriction to a specified set of rows, with the converse realized by a
contraction with zero rows off the image of R. -/
theorem row_restrict_iff (D : Mat s r) (R : Fin k ↪ Fin s) (z : Vec k) :
    z∈schurBody (D.submatrix R id) ↔ pad R z∈schurBody D := by
  simp only [schurBody_eq_factors]
  constructor
  · rintro ⟨Y,c,hY,hc,he⟩
    let W := fun j i => pad R (fun t => Y t i) j
    refine ⟨W,c,?_,hc,?_⟩
    · intro x
      have eq : (W : Mat s r)*ᵥ x=pad R (Y*ᵥx) := by
        funext j; by_cases h : ∃ t, R t=j
        · obtain ⟨t,rfl⟩ := h; simp [W,mulVec,dotProduct,pad_in]
        · simp [W,mulVec,dotProduct,pad_out R _ h]
      rw [eq,sq_pad]; exact hY x
    · intro j; by_cases h : ∃ t, R t=j
      · obtain ⟨t,rfl⟩ := h; simpa [W,pad_in] using he t
      · simp [W,pad_out R _ h]
  · rintro ⟨Y,c,hY,hc,he⟩
    exact ⟨Y.submatrix R id,c,fun x => (restrict_sq R (Y*ᵥx)).trans (hY x),hc,
      fun t => by simpa [submatrix,pad_in] using he (R t)⟩

theorem restrict_body (D : Mat s r) (R : Fin k ↪ Fin s) {x : Vec s} (hx : x∈schurBody D) :
    (fun t => x (R t)) ∈ schurBody (D.submatrix R id) := by
  rw [schurBody_eq_factors] at hx ⊢
  obtain ⟨Y,c,hY,hc,he⟩ := hx
  exact ⟨Y.submatrix R id,c,fun v => (restrict_sq R (Y*ᵥv)).trans (hY v),hc,fun t => he (R t)⟩

/-- Both set relations in (geom:row-restriction), for arbitrary matrices and embeddings. -/
theorem row_restriction (D : Mat s r) (R : Fin k ↪ Fin s) :
    (fun z : Vec s => fun j => z (R j)) '' schurBody D = schurBody (D.submatrix R id) ∧
    pad R '' schurBody (D.submatrix R id) ⊆ schurBody D := by
  refine ⟨Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩; exact restrict_body D R hz
  · intro z hz
    exact ⟨pad R z,(row_restrict_iff D R z).mp hz,funext (pad_in R z)⟩
  · rintro _ ⟨z,hz,rfl⟩; exact (row_restrict_iff D R z).mp hz

end Paper.Threshold
