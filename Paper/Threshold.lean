import Paper.JointOuterCoordinates
import Paper.ExactLiftsStatement
import Paper.SylvesterDimension
import Mathlib.Data.Int.Log

/-! Euclidean Schur multipliers and the geometric threshold masks of Section 9. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts JointOuter Matrix Set
open scoped Pointwise
variable {s r : ℕ}

abbrev Op (s r : ℕ) := Space r →L[ℝ] Space s

def entries (Y : Op s r) : Mat s r := Matrix.toEuclideanLin.symm Y.toLinearMap

@[simp] theorem action_entries (Y : Op s r) : action (entries Y)=Y := by
  apply ContinuousLinearMap.ext; intro x
  exact LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply Y.toLinearMap) x

@[simp] theorem entries_action (W : Mat s r) : entries (action W)=W := by
  exact Matrix.toEuclideanLin.symm_apply_apply W

def schurMultiplier (D : Mat s r) : Op s r →L[ℝ] Op s r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => action (D.hadamard (entries Y))
      map_add' := by
        intro Y Z
        have he : entries (Y+Z)=entries Y+entries Z := Matrix.toEuclideanLin.symm.map_add _ _
        rw [he,Matrix.hadamard_add]
        ext x j; simp [action,Matrix.toEuclideanLin,map_add]
      map_smul' := by
        intro a Y
        have he : entries (a • Y)=a • entries Y := Matrix.toEuclideanLin.symm.map_smul _ _
        rw [he,Matrix.hadamard_smul]
        ext x j; simp [action,Matrix.toEuclideanLin,map_smul] }

@[simp] theorem schur_action (D W : Mat s r) : schurMultiplier D (action W)=action (D.hadamard W) := by
  change action (D.hadamard (entries (action W)))=_; rw [entries_action]

def cauchy (g : Vec s) (a : Vec r) : Mat s r := fun j i => g j/(g j+a i)

def level (x : ℝ) : ℤ := Int.log 4 x

theorem level_bounds {x : ℝ} (hx : 0<x) : (4:ℝ)^level x≤x ∧ x<(4:ℝ)^(level x+1) :=
  ⟨Int.zpow_log_le_self (b:=4) (by norm_num) hx,Int.lt_zpow_succ_log_self (b:=4) (by norm_num) x⟩

def threshold (g : Vec s) (a : Vec r) : Mat s r :=
  fun j i => if a i=0 ∨ level (a i)<level (g j) then 1 else 0

theorem threshold_mask (g : Vec s) (a : Vec r) {i₀ : Fin r} (h0 : a i₀=0) :
    (∀ j i, threshold g a j i=0 ∨ threshold g a j i=1) ∧
    (∀ j, threshold g a j i₀=1) ∧
    (∀ j k, {i | threshold g a j i=1} ⊆ {i | threshold g a k i=1} ∨
             {i | threshold g a k i=1} ⊆ {i | threshold g a j i=1}) := by
  refine ⟨fun j i => by unfold threshold; split_ifs <;> simp,fun j => by simp [threshold,h0],?_⟩
  have inc (j k : Fin s) (h : level (g j) ≤ level (g k)) :
      {i | threshold g a j i=1} ⊆ {i | threshold g a k i=1} := by
    intro i hi
    simp [threshold] at hi ⊢
    exact fun ha => (hi ha).trans_le h
  intro j k
  exact (le_total (level (g j)) (level (g k))).imp (inc j k) (inc k j)

/-- An all-ones column realizes every vector of Euclidean norm at most one. -/
theorem ball_subset_schur (D : Mat s r) (i₀ : Fin r) (h : ∀ j, D j i₀=1)
    (z : Space s) (hz : ‖z‖≤1) : z.ofLp∈schurBody D := by
  classical
  rw [schurBody_eq_factors]
  let W : Mat s r := fun j => Pi.single i₀ (z j)
  have coord (j) (x : Vec r) : (W*ᵥx) j=z j*x i₀ := by simp [W,mulVec]
  have z2 : ∑ j, (z j)^2 ≤ 1 := by simpa [←EuclideanSpace.real_norm_sq_eq] using pow_le_pow_left₀ (norm_nonneg _) hz 2
  refine ⟨W,Pi.single i₀ 1,fun x => ?_,?_,fun j => ?_⟩
  · simp only [coord,mul_pow,←Finset.sum_mul,one_pow,one_mul]
    calc _ ≤ (x i₀)^2 := by simpa using mul_le_mul_of_nonneg_right z2 (sq_nonneg (x i₀))
         _ ≤ _ := Finset.single_le_sum (f:=fun i => (x i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
  · rw [Finset.sum_eq_single i₀ (by intro i _ hi; simp [Pi.single_eq_of_ne hi]) (by simp)]
    simp
  · rw [Finset.sum_eq_single i₀ (by intro i _ hi; simp [Pi.single_eq_of_ne hi]) (by simp)]
    simp [W,h]

/-- A distance of at most three between the Schur multipliers gives the exact
factor-four body containment whenever the comparison symbol has an all-ones column. -/
theorem body_four_of_distance (D B : Mat s r) (i₀ : Fin r) (h : ∀ j, B j i₀=1)
    (dist : ‖schurMultiplier D-schurMultiplier B‖≤3) :
    schurBody D ⊆ (4:ℝ) • schurBody B := by
  rintro z ⟨Y,c,hY,hc,rfl⟩
  let Z := ((schurMultiplier D-schurMultiplier B) (action Y)) c
  let b := action (B.hadamard Y) c
  have bb : b.ofLp∈schurBody B := ⟨Y,c,hY,hc,rfl⟩
  have op := ((schurMultiplier D-schurMultiplier B).le_opNorm (action Y)).trans
    (mul_le_mul dist hY (norm_nonneg _) (by norm_num))
  have zz : ‖Z‖≤3 := (((schurMultiplier D-schurMultiplier B) (action Y)).le_opNorm c).trans
    (by nlinarith [mul_le_mul op hc (norm_nonneg c) (by norm_num)])
  have unit : ((3:ℝ)⁻¹ • Z).ofLp∈schurBody B := ball_subset_schur B i₀ h _ (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]; linarith)
  have cv : Convex ℝ (schurBody B) := by rw [schurBody_eq_factors]; exact factors_convex .. 
  have mem := cv bb unit (show (0:ℝ)≤1/4 by norm_num) (show (0:ℝ)≤3/4 by norm_num) (by norm_num)
  apply (mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (4:ℝ)≠0) _ _).mpr
  convert mem using 1
  change (4:ℝ)⁻¹ • (action (D.hadamard Y) c).ofLp =
    (1/4:ℝ) • b.ofLp+(3/4:ℝ) • ((3:ℝ)⁻¹ • Z).ofLp
  dsimp only [Z,b]; simp only [_root_.sub_apply,schur_action]
  funext j; change (4:ℝ)⁻¹*((action (D.hadamard Y) c) j) = (1/4:ℝ)*((action (B.hadamard Y) c) j)+(3/4:ℝ)*((3:ℝ)⁻¹*(((action (D.hadamard Y) c) j)-((action (B.hadamard Y) c) j))); ring

end Paper.Threshold


