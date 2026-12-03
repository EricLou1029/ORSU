import Paper.Theorem10_2
import Paper.JointMomentClipping

/-! The two homogeneous gauge comparisons for the moment decoder on the joint prior. -/
noncomputable section
namespace Paper.JointMoment
open Set Real ScalarPrice GaussianClip Moment ExactLifts SpectralRecovery MeasureTheory
open scoped Pointwise
variable {n r s p m : ℕ}

private theorem max_sq {a b : ℝ} (_ha : 0≤a) (_hb : 0≤b) : (max a b)^2 ≤ a^2+b^2 := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]; linarith [sq_nonneg a]
  · rw [max_eq_left h]; linarith [sq_nonneg b]

/-- A point is normalized simultaneously in the ball and in a linear gauge constraint. -/
theorem scale_into {S : Set (Space s)} (hc : Convex ℝ S) (hs : IsClosed S) (h0 : S ∈ nhds 0)
    (J : Space n →L[ℝ] Space s) {M : ℝ} (hM : 0<M) {x : Space n} (hx : x≠0) :
    let t := max (‖x‖/M) (gauge S (J x))
    0<t ∧ ‖t⁻¹ • x‖≤M ∧ J (t⁻¹ • x)∈S := by
  intro t
  have ht : 0<t := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hx) hM) (le_max_left ..)
  refine ⟨ht,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),←div_eq_inv_mul,div_le_iff₀ ht]
    simpa [mul_comm] using (div_le_iff₀ hM).mp (show ‖x‖/M≤t from le_max_left ..)
  · rw [map_smul,←hs.closure_eq,←gauge_le_one_iff_mem_closure hc h0,gauge_smul_of_nonneg (inv_pos.mpr ht).le]
    change t⁻¹*gauge S (J x)≤1
    rw [←div_eq_inv_mul,div_le_one ht]
    exact le_max_right ..

theorem joint_gauge_le {C : Set (Space n)} {S : Set (Space s)} (hc : Convex ℝ S)
    (hs : IsClosed S) (h0 : S∈nhds 0) (J : Space n →L[ℝ] Space s) {M : ℝ} (hM : 0<M)
    (inner : {x : Space n | ‖x‖≤M ∧ J x∈S} ⊆ (3:ℝ) • C) (x : Space n) :
    (gauge C x)^2 ≤ 9*(‖x‖^2/M^2+(gauge S (J x))^2) := by
  by_cases hx : x=0
  · simp [hx,gauge_zero]
  let t := max (‖x‖/M) (gauge S (J x))
  obtain ⟨ht,hm,hm'⟩ := scale_into hc hs h0 J hM hx
  have one : gauge C (t⁻¹ • x) ≤ 3 := gauge_le_of_mem (by norm_num) (inner ⟨hm,hm'⟩)
  rw [gauge_smul_of_nonneg (inv_pos.mpr ht).le] at one
  change t⁻¹*gauge C x≤3 at one
  rw [←div_eq_inv_mul,div_le_iff₀ ht] at one
  have sq := (sq_le_sq₀ (gauge_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤3) ht.le)).mpr one
  have mx := max_sq (div_nonneg (norm_nonneg x) hM.le) (gauge_nonneg (J x) (s:=S))
  change t^2≤_ at mx; rw [div_pow] at mx
  nlinarith only [sq,mx]

/-- When the square prior itself imposes the ball, only one observation trace
is required in the second-moment comparison. -/
theorem joint_target_le {C : Set (Space n)} (hc : Convex ℝ C) (hC : IsCompact C) (h0 : C∈nhds 0)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p)
    {ε r : ℝ} (he : 0<ε) (hr : 0≤r) (fit : ∀ x∈C, ‖O x‖≤ε → ‖T x‖≤r) (x : Space n) :
    ‖T x‖^2 ≤ r^2*((gauge C x)^2+‖O x‖^2/ε^2) := by
  by_cases hx : x=0
  · simp [hx,gauge_zero]
  let t := max (gauge C x) (‖O x‖/ε)
  have gx : 0<gauge C x := (gauge_pos (absorbent_nhds_zero h0) (hC.isVonNBounded (𝕜:=ℝ))).mpr hx
  have ht : 0<t := gx.trans_le (le_max_left ..)
  have cm : t⁻¹ • x∈C := by
    rw [←hC.isClosed.closure_eq,←gauge_le_one_iff_mem_closure hc h0,gauge_smul_of_nonneg (inv_pos.mpr ht).le]
    change t⁻¹*gauge C x≤1
    rw [←div_eq_inv_mul,div_le_one ht]; exact le_max_left ..
  have noise : ‖O (t⁻¹ • x)‖≤ε := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),←div_eq_inv_mul,div_le_iff₀ ht]
    simpa [mul_comm] using (div_le_iff₀ he).mp (show ‖O x‖/ε≤t from le_max_right ..)
  have y := fit _ cm noise
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),←div_eq_inv_mul,div_le_iff₀ ht] at y
  have sq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr ht.le)).mpr y
  rw [mul_pow] at sq
  have mx := max_sq (gauge_nonneg x (s:=C)) (div_nonneg (norm_nonneg (O x)) he.le)
  rw [div_pow] at mx
  exact sq.trans (mul_le_mul_of_nonneg_left mx (sq_nonneg r))
end Paper.JointMoment
