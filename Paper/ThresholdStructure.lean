import Paper.NestedNorm
import Paper.NestedRadius

/-! Lemma 9.1, with the stated Cauchy symbol and the actual number of distinct row supports. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts JointOuter Sylvester Set
open scoped Pointwise
variable {s r : ℕ}

/-- The geometric levels give the mask, its exact triangular radial representation,
its dimension-independent Schur distance from the Cauchy multiplier, and both
effective-level bounds on the Cauchy multiplier norm. -/
theorem threshold_structure (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) :
    let B := cauchy g a
    let D := threshold g a
    let k := rowCount D
    let q := ‖schurMultiplier B‖
    (∀ j i, D j i=0 ∨ D j i=1) ∧ (∀ j, D j i₀=1) ∧
    (∀ j l, support D j⊆support D l ∨ support D l⊆support D j) ∧
    ‖schurMultiplier B-schurMultiplier D‖≤3 ∧
    (1/4:ℝ) • schurBody D ⊆ schurBody B ∧ schurBody B ⊆ (4:ℝ) • schurBody D ∧
    ∃ c : ChainCodes D k, (∀ z, z∈schurBody D ↔ rowLengths c z∈schurBody (TriangularLower.mask k)) ∧
      (∀ z, gauge (schurBody D) z = gauge (schurBody (TriangularLower.mask k)) (rowLengths c z)) ∧
      ‖schurMultiplier D‖=‖schurMultiplier (TriangularLower.mask k)‖ ∧
      max 1 (harmonicSum k/Real.pi-3)≤q ∧ q≤3+beta k ∧
      3+beta k≤4+harmonicSum (k-1)/Real.pi := by
  dsimp only
  let D := threshold g a
  let k := rowCount D
  obtain ⟨binary,ones,chain⟩ := threshold_mask g a hz
  obtain ⟨c⟩ := threshold_codes g a hz
  have hf := threshold_body_comparison g a hg ha i₀ hz
  have inc : (1/4:ℝ) • schurBody D⊆schurBody (cauchy g a) := by
    rintro _ ⟨x,hx,rfl⟩
    have he := (mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (4:ℝ)≠0) _ _).mp (hf.1 hx)
    simpa only [one_div] using he
  have pos : 0<k := (Nat.zero_le _).trans_lt (c.row j₀).isLt
  have hcmp := cauchy_norm_compare g a hg ha
  have lo := nested_lower c pos
  have up := nested_upper c
  have lb := one_le_multiplier (cauchy g a) i₀ (fun j => by simp [cauchy,hz,(hg j).ne']) j₀
  have hβ := beta_le_harmonic (k-1)
  rw [Nat.sub_add_cancel pos] at hβ
  refine ⟨binary,ones,?_,schur_distance g a hg ha,inc,hf.2,c,radial_compression c,radial_gauge c,
    nested_norm_eq c,max_le lb (by linarith [hcmp.2]),by linarith [hcmp.1],by linarith⟩
  intro j l
  simpa [support,Finset.subset_iff] using chain j l
end Paper.Threshold

