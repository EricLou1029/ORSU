import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Capped compression, Lemma B.1 of the paper.
The quantitative estimate below bounds the Rayleigh quotient directly by completing
a scalar square.  This avoids a separate choice of basis when the residual is zero. -/

noncomputable section
namespace PaperGeometry
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem residual_vector_bound (u x : E) (hu : ‖u‖ = 1) :
    let t := ⟪u,x⟫_ℝ
    ‖(2*t) • x - t^2 • u‖ ≤ (2 / Real.sqrt 3) * ‖x‖^2 := by
  let t := ⟪u,x⟫_ℝ
  change ‖(2*t) • x - t^2 • u‖ ≤ (2 / Real.sqrt 3) * ‖x‖^2
  have hv : ‖(2*t) • x - t^2 • u‖^2 = 4*t^2*‖x‖^2 - 3*t^4 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq u, hu, real_inner_comm u x]
    dsimp [t]
    ring
  have hc : (2 / Real.sqrt 3)^2 = (4/3 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hb : 0 ≤ (2 / Real.sqrt 3) * ‖x‖^2 := by positivity
  apply le_of_sq_le_sq _ hb
  rw [mul_pow, hc, hv]
  nlinarith only [sq_nonneg (3*t^2 - 2*‖x‖^2)]

/-- The compression also preserves kernel vectors orthogonal to the new null direction. -/
theorem capped_compression_kernel (B : E →L[ℝ] E) (β : ℝ) (u : E)
    (hB : B.IsPositive) (hcap : (β • ContinuousLinearMap.id ℝ E - B).IsPositive)
    (hu : ‖u‖ = 1) :
    ∃ J : E →L[ℝ] E, J.IsPositive ∧ (β • ContinuousLinearMap.id ℝ E - J).IsPositive ∧
      J u = 0 ∧ (∀ z, ⟪u,z⟫_ℝ = 0 → B z = 0 → J z = 0) ∧
      ‖J-B‖ ≤ (2 / Real.sqrt 3) * ‖B u‖ := by
  let U := (Submodule.span ℝ ({u}:Set E)).orthogonal
  let P := U.starProjection
  let J := P.comp (B.comp P)
  have hP (x : E) : P x = x - ⟪u,x⟫_ℝ • u := by
    change (Submodule.span ℝ ({u}:Set E)).orthogonal.starProjection x = _
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hu]
  have hJ : J.IsPositive := hB.conj_starProjection U
  have quad (x : E) : ⟪J x,x⟫_ℝ = ⟪B (P x),P x⟫_ℝ := U.starProjection_isSymmetric _ _
  have cap (x : E) : ⟪B x,x⟫_ℝ ≤ β * ‖x‖^2 := by
    have hz := hcap.inner_nonneg_left x
    simpa [sub_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sub_nonneg] using hz
  have hβ : 0 ≤ β := by
    have := (hB.inner_nonneg_left u).trans (cap u)
    simpa [hu] using this
  have hId : (β • ContinuousLinearMap.id ℝ E).IsSymmetric := by
    intro x y
    simp [real_inner_smul_left, real_inner_smul_right]
  refine ⟨J,hJ,?_,?_,?_,?_⟩
  · apply (ContinuousLinearMap.isPositive_iff _).mpr
    refine ⟨hId.sub hJ.isSymmetric, fun x => ?_⟩
    have h := U.norm_starProjection_apply_le x
    have hsq : ‖P x‖^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hbnd := (cap (P x)).trans (mul_le_mul_of_nonneg_left hsq hβ)
    simpa [sub_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      quad, sub_nonneg] using hbnd
  · have hpu : P u = 0 := by simp [hP, hu]
    simp [J, hpu]
  · intro z hz hBz
    simp [J, hP z, hz, hBz]
  · rw [norm_sub_rev, ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _
      (hB.isSymmetric.sub hJ.isSymmetric)]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simp [hx]
    let t := ⟪u,x⟫_ℝ
    let v := (2*t) • x - t^2 • u
    have hform : ⟪(B-J) x,x⟫_ℝ = ⟪B u,v⟫_ℝ := by
      simp only [sub_apply, inner_sub_left, quad, hP, map_sub, map_smul,
        inner_sub_right, real_inner_smul_left, real_inner_smul_right, v, t]
      rw [hB.inner_left_eq_inner_right x u, real_inner_comm (B u) x]
      ring
    have habs : |⟪(B-J) x,x⟫_ℝ| ≤ ((2 / Real.sqrt 3)*‖B u‖)*‖x‖^2 := by
      rw [hform]
      calc
        _ ≤ ‖B u‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖B u‖ * ((2 / Real.sqrt 3) * ‖x‖^2) :=
          mul_le_mul_of_nonneg_left (residual_vector_bound u x hu) (norm_nonneg _)
        _ = _ := by ring
    change |⟪(B-J) x,x⟫_ℝ / ‖x‖^2| ≤ _
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖x‖), div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
    exact habs

/-- Capped positive compression with a unit vector in its kernel (Lemma B.1). -/
theorem capped_compression (B : E →L[ℝ] E) (β : ℝ) (u : E)
    (hB : B.IsPositive) (hcap : (β • ContinuousLinearMap.id ℝ E - B).IsPositive)
    (hu : ‖u‖ = 1) :
    ∃ J : E →L[ℝ] E, J.IsPositive ∧ (β • ContinuousLinearMap.id ℝ E - J).IsPositive ∧
      J u = 0 ∧ ‖J-B‖ ≤ (2 / Real.sqrt 3) * ‖B u‖ := by
  obtain ⟨J,hJ,hcapJ,hJu,_,hd⟩ := capped_compression_kernel B β u hB hcap hu
  exact ⟨J,hJ,hcapJ,hJu,hd⟩

/-- Deficit version of the second assertion of Lemma B.1. -/
theorem capped_top_completion (A : E →L[ℝ] E) (β δ : ℝ) (u : E)
    (hA : A.IsPositive) (hcap : (β • ContinuousLinearMap.id ℝ E - A).IsPositive)
    (hu : ‖u‖ = 1) (hdef : ‖(β • ContinuousLinearMap.id ℝ E - A) u‖ ≤ Real.sqrt 3 * δ / 2) :
    ∃ C : E →L[ℝ] E, C.IsPositive ∧ (β • ContinuousLinearMap.id ℝ E - C).IsPositive ∧
      C u = β • u ∧ ‖C-A‖ ≤ δ := by
  let Iβ := β • ContinuousLinearMap.id ℝ E
  have hcap' : (Iβ - (Iβ-A)).IsPositive := by simpa only [sub_sub_cancel] using hA
  obtain ⟨J,hJ,hJC,hJu,hclose⟩ := capped_compression (Iβ-A) β u hcap hcap' hu
  refine ⟨Iβ-J, hJC, ?_, ?_, ?_⟩
  · change (Iβ - (Iβ-J)).IsPositive
    simpa only [sub_sub_cancel] using hJ
  · simp [Iβ, hJu]
  · have heq : (Iβ-J)-A = -(J-(Iβ-A)) := by abel
    rw [heq, norm_neg]
    have h := mul_le_mul_of_nonneg_left hdef (by positivity : 0 ≤ (2 / Real.sqrt 3))
    calc
      _ ≤ _ := hclose
      _ ≤ (2 / Real.sqrt 3) * (Real.sqrt 3 * δ / 2) := h
      _ = δ := by field_simp

end PaperGeometry
