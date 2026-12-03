import Paper.NestedNorm
import Paper.NestedRadius

/-! Removing identically zero output rows, including the empty case at the start of §8. -/
noncomputable section
namespace Paper.Threshold
open Set ScalarPrice ExactLifts Matrix
open scoped Pointwise
variable {s r k : ℕ}

theorem zero_symbol_body : schurBody (0 : Mat s r)={(0:Vec s)} := by
  ext z; constructor
  · rintro ⟨Y,c,_,_,eq⟩; simpa using eq.symm
  · rintro (rfl : z=0); exact ⟨0,0,by simp,by simp,by simp⟩

theorem remove_zero_rows (D : Mat s r) (R : Fin k ↪ Fin s)
    (out : ∀ j,j∉range R → ∀ i,D j i=0) :
    schurBody D = pad R '' schurBody (D.submatrix R id) ∧
    (∀ z : Vec k,gauge (schurBody D) (pad R z)=gauge (schurBody (D.submatrix R id)) z) ∧
    ‖schurMultiplier D‖=‖schurMultiplier (D.submatrix R id)‖ := by
  classical
  have eq : schurBody D=pad R '' schurBody (D.submatrix R id) := by
    apply Subset.antisymm _ (row_restriction D R).2
    intro z hz
    refine ⟨fun j=>z (R j),restrict_body D R hz,?_⟩
    funext j
    by_cases h : j∈range R
    · obtain ⟨k,rfl⟩ := h; rw [pad_in]
    · rw [pad_out R _ h]
      obtain ⟨Y,c,_,_,rfl⟩ := hz
      simp [mulVec,dotProduct,hadamard_apply,out j h]
  have pad_smul (t : ℝ) (z : Vec k) : t • pad R z=pad R (t • z) := by
    funext j
    by_cases h : j∈range R
    · obtain ⟨i,rfl⟩ := h; simp [Pi.smul_apply,pad_in]
    · simp [Pi.smul_apply,pad_out R _ h]
  have per (x : Vec k) : ‖WithLp.toLp 2 (pad R x)‖=‖WithLp.toLp 2 x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq]
    calc _ = ∑ j ∈ Finset.univ.image R,(pad R x j)^2 := by
              apply (Finset.sum_subset (Finset.subset_univ _) _).symm
              intro i _ h; rw [pad_out R x (by simpa using h)]; norm_num
         _ = ∑ j,(pad R x (R j))^2 := Finset.sum_image (fun _ _ _ _ e=>R.injective e)
         _ = _ := by simp only [pad_in]
  refine ⟨eq,?_,le_antisymm ?_ ?_⟩
  · intro z; rw [gauge_def',gauge_def']; congr 1
    ext t; simp only [mem_ofPred_eq,mem_Ioi,pad_smul,←row_restrict_iff]
  · apply (radius_characterization D (norm_nonneg (schurMultiplier (D.submatrix R id)))).mpr; intro z hz
    obtain ⟨y,hy,e⟩ := eq ▸ hz
    have n := per y
    rw [show z=WithLp.toLp 2 (pad R y) from congrArg (WithLp.toLp 2) e.symm,n]
    exact factor_radius_bound _ (WithLp.toLp 2 y) hy
  · apply (radius_characterization (D.submatrix R id) (norm_nonneg (schurMultiplier D))).mpr; intro z hz
    rw [←show ‖WithLp.toLp 2 (pad R z.ofLp)‖=‖z‖ from per _]
    exact factor_radius_bound D _ ((row_restrict_iff D R _).mp hz)
end Paper.Threshold
