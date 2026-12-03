import ScalarPrice.Basic
import Mathlib.Topology.ContinuousMap.Compact

open Set Metric

noncomputable section
namespace ScalarPrice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- On a compact signal set, a scalar linear decoder attains the minimax
linear risk, including at zero noise and with redundant observations. -/
theorem linearRisk_attained {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] ℝ} {ε : ℝ}
    (hK : IsCompact K) (_hne : K.Nonempty) (_hε : 0 ≤ ε) :
    ∃ L : F →L[ℝ] ℝ, Bounds K O T ε L (linearRisk K O T ε) := by
  classical
  let I : Set (E × F) := K ×ˢ closedBall (0:F) ε
  let : CompactSpace I := isCompact_iff_compactSpace.mp (hK.prod (isCompact_closedBall (0:F) ε))
  let g : C(I, ℝ) := ⟨fun p => T p.val.1, T.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
  let obs : C(I, F) := ⟨fun p => O p.val.1 + p.val.2,
    (O.continuous.comp (continuous_fst.comp continuous_subtype_val)).add
      (continuous_snd.comp continuous_subtype_val)⟩
  let A : (F →L[ℝ] ℝ) →ₗ[ℝ] C(I, ℝ) :=
    { toFun := fun L => ⟨fun i => L (obs i), L.continuous.comp obs.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := LinearMap.range A
  let err := fun p : P => ‖(p.val : C(I, ℝ)) - g‖
  have herr : Continuous err := (continuous_subtype_val.sub continuous_const).norm
  let B := closedBall (0:P) (2*‖g‖)
  have hzero : (0:P) ∈ B := by simp [B, norm_nonneg]
  obtain ⟨p, _, hp⟩ := (isCompact_closedBall (0:P) (2*‖g‖)).exists_isMinOn
    ⟨0,hzero⟩ herr.continuousOn
  have best (q : P) : err p ≤ err q := by
    by_cases hq : q ∈ B
    · exact isMinOn_iff.mp hp q hq
    · have hle := isMinOn_iff.mp hp 0 hzero
      have hz : err (0:P) = ‖g‖ := by simp [err]
      rw [hz] at hle
      have hq' : 2*‖g‖ < ‖q‖ := by simpa [B, mem_closedBall] using hq
      have ht := norm_sub_le (q.val - g) (-g)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
      exact hle.trans (by dsimp [err]; change 2*‖g‖ < ‖q.val‖ at hq'; linarith)
  obtain ⟨L,hL⟩ := p.2
  let R := {r | ∃ J : F →L[ℝ] ℝ, Bounds K O T ε J r}
  have hLp : Bounds K O T ε L (err p) := by
    refine ⟨norm_nonneg _, ?_⟩
    intro x hx e he
    let i : I := ⟨(x,e), ⟨hx, by simpa [mem_closedBall] using he⟩⟩
    have h := (p.val - g).norm_coe_le_norm i
    calc
      |L (O x + e) - T x| = |p.val i - g i| := by rw [← hL]; rfl
      _ ≤ err p := h
  have hmin : err p ≤ sInf R := by
    have hneR : R.Nonempty := ⟨err p, L, hLp⟩
    apply le_csInf hneR
    rintro r ⟨J,hr,hJ⟩
    let q : P := ⟨A J, J, rfl⟩
    apply (best q).trans
    apply ((q.val - g).norm_le hr).mpr
    rintro ⟨⟨x,e⟩,hx,he⟩
    exact hJ x hx e (by simpa [mem_closedBall] using he)
  exact ⟨L, hLp.1.trans hmin, fun x hx e he => (hLp.2 x hx e he).trans hmin⟩

end ScalarPrice
