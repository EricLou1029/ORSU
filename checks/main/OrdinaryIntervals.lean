import Paper.KLArchiveIntervals
noncomputable section
namespace FreshNonGaussian
open Paper Reporting GaussianArchive ScalarPrice Set MeasureTheory
open scoped RealInnerProductSpace NNReal

/-- Compose the interval theorem for any measurable covariance estimate,
without a Gaussian sample or a presumed feasible-fiber witness. -/
theorem all_intervals {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n m : ℕ} (C : Endom n) (A : Ω → Endom n)
    (hC : C.IsPositive) (hA : ∀ ω, (A ω).IsPositive) (ma : Measurable A)
    (ξ α β : ℝ) (hξ : 0 < ξ) (B : Set Ω) (mb : MeasurableSet B)
    (pa : 1-α ≤ P.real {ω | ‖A ω-C‖ ≤ ξ}) (pb : 1-β ≤ P.real B)
    (k : Ω → J → Fin n) (v w : Ω → J → Fin n → Space n) (a b : Ω → J → Fin n → ℝ)
    (x : Ω → Space n) (M : Ω → J → ℝ≥0) (κ ε : Ω → J → ℝ)
    (O : Ω → J → Space n →L[ℝ] Space m) (y : Ω → J → Space m) (ℓ : Ω → J → Space n →L[ℝ] ℝ)
    (phys : ∀ ω ∈ B, ∀ j, OrderedFrame C (v ω j) (a ω j) ∧ OrderedFrame (A ω) (w ω j) (b ω j) ∧
      ‖x ω‖ ≤ M ω j ∧ ‖x ω-(leadingSpan (v ω j) (k ω j)).starProjection (x ω)‖ ≤ κ ω j ∧
      ‖O ω j (x ω)-y ω j‖ ≤ ε ω j) (pick : Ω → J) :
    let q := fun ω j => ScalarIntervalData.ofFrame (w ω j) (b ω j) (k ω j) ξ
      (M ω j) (κ ω j) (ε ω j) (O ω j) (y ω j) (ℓ ω j)
    let G := {ω | ‖A ω-C‖ ≤ ξ} ∩ B
    ∃ I : IntervalReport (ScalarIntervalData n m), MeasurableSet G ∧
      max 0 (1-α-β) ≤ P.real G ∧ ∀ ω ∈ G,
        (∀ j, ℓ ω j (x ω) ∈ Icc (I.lower (q ω j)) (I.upper (q ω j))) ∧
        |I.midpoint (q ω (pick ω))-ℓ ω (pick ω) (x ω)| ≤ I.halfWidth (q ω (pick ω)) := by
  intro q G
  have measA : MeasurableSet {ω | ‖A ω-C‖ ≤ ξ} :=
    measurableSet_le (Continuous.measurable (f:=fun z : Endom n => ‖z-C‖) (by fun_prop) |>.comp ma) measurable_const
  have dim : 0 < n := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact Nat.zero_lt_of_lt (k ω (pick ω)).isLt
  have witness : ∀ ω ∈ {ω | ‖A ω-C‖ ≤ ξ}, ω ∈ B → ∀ j,
      ∃ z : Space n, ⟪z,(q ω j).W z⟫ ≤ (q ω j).R^2 ∧
      ‖(q ω j).O z-(q ω j).y‖ ≤ (q ω j).ν ∧ ‖x ω-z‖ ≤ (q ω j).κ := by
    intro ω ha hb j
    obtain ⟨pop,emp,amp,dist,noise⟩ := phys ω hb j
    let z := (leadingSpan (v ω j) (k ω j)).starProjection (x ω)
    have member := population_projection hC pop (k ω j) ha amp
    have inner := recoveryEllipsoid_outer (hA ω) emp (k ω j) hξ (M ω j).coe_nonneg member
    rw [recoveryEllipsoid_eq_sublevel _ (ellipsoidBeta_pos _ _ _).le] at inner
    refine ⟨z,inner,?_,dist⟩
    have diff := norm_sub_le_norm_sub_add_norm_sub (O ω j z) (O ω j (x ω)) (y ω j)
    have bound := ((O ω j).le_opNorm (z-x ω)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev z (x ω)).le.trans dist) (norm_nonneg _))
    rw [map_sub] at bound
    change ‖O ω j z-y ω j‖ ≤ ε ω j+‖O ω j‖*κ ω j
    linarith
  obtain ⟨I,_,_,prob,ok⟩ := ellipsoid_simultaneous_intervals P measA mb pa pb
    (@ScalarIntervalData.W n m) ScalarIntervalData.R ScalarIntervalData.ν ScalarIntervalData.κ
    ScalarIntervalData.M ScalarIntervalData.O ScalarIntervalData.y ScalarIntervalData.ℓ
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))
    (fun q => q.1.property.1) (fun q => q.1.property.2) (fun q => q.2.1.coe_nonneg)
    dim q x witness pick
  exact ⟨I,measA.inter mb,prob,fun ω good => ⟨fun j => ((ok ω good).1 j).1,(ok ω good).2.2.1⟩⟩
#print axioms all_intervals
end FreshNonGaussian
