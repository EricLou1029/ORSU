import Paper.ArchiveReporting
import Paper.ReportingRules
import Paper.KLArchiveIntervals
import Paper.Discrepancy
noncomputable section
namespace FreshPaperAudit
open Paper Paper.Reporting ScalarPrice Set MeasureTheory
open scoped RealInnerProductSpace
attribute [local instance] Paper.Reporting.opMeasurable Paper.Reporting.opBorel

/-- Appendix I with an arbitrary covariance estimate, adaptive rank, and
observation and target chosen after the common good event has been fixed. -/
theorem common_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (C : Endom n) (A : Ω → Endom n) (hC : C.IsPositive)
    (hA : ∀ ω, (A ω).IsPositive) (meas : Measurable A)
    (ξ α β : ℝ) (hξ : 0 < ξ) (B : Set Ω) (mb : MeasurableSet B)
    (archive : 1-α ≤ μ.real {ω | ‖A ω-C‖ ≤ ξ}) (phys : 1-β ≤ μ.real B) :
    let G := {ω | ‖A ω-C‖ ≤ ξ} ∩ B
    MeasurableSet G ∧ max 0 (1-α-β) ≤ μ.real G ∧
      ∀ ω ∈ G, ∀ v w a b, OrderedFrame C v a → OrderedFrame (A ω) w b →
      ∀ (k : Fin n) (x : Space n) (M κ ε : ℝ), ‖x‖ ≤ M →
      ‖x-(leadingSpan v k).starProjection x‖ ≤ κ →
      ∀ {m p} (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) (e : Space m),
      ‖e‖ ≤ ε →
      let E := recoveryEllipsoid (spectralDeficit w b k) (ellipsoidBeta b k ξ) ξ M
      let ν := ε+‖O‖*κ
      (∃ u ∈ E, ‖O u-(O x+e)‖ ≤ ν ∧ ‖x-u‖ ≤ κ) ∧
      ∀ D, VectorRisk.bounds E O T ν D (VectorRisk.risk E O T ν) →
        ‖D (O x+e)-T x‖ ≤ VectorRisk.risk E O T ν + ‖T‖*κ := by
  intro G
  obtain ⟨mg,pg,ok⟩ := archive_simultaneous μ C A hC hA meas hξ mb phys archive
  refine ⟨mg,pg,?_⟩
  intro ω good v w a b pop emp k x M κ ε size diff m p O T e noise E ν
  let u := (leadingSpan v k).starProjection x
  have hu := population_projection hC pop k good.1 size
  have member := recoveryEllipsoid_outer (hA ω) emp k hξ ((norm_nonneg x).trans size) hu
  have cost : ‖O (u-x)‖ ≤ ‖O‖*κ :=
    (O.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_sub_rev u x).le.trans diff) (norm_nonneg _))
  have fiber : ‖O u - (O x + e)‖ ≤ ν := by
    rw [show O u - (O x+e)=O (u-x)-e by rw [map_sub]; abel]
    exact (norm_sub_le ..).trans (by dsimp [ν]; linarith)
  exact ⟨⟨u,member,fiber,diff⟩,ok ω good v w a b pop emp k x M κ ε size diff O T e noise⟩

/-- The radius of the physical model is at least half the separation of two
targets at a common datum, without independence or a Cartesian product. -/
theorem coupled_equal_if_extreme {Z : Type*} {m : ℕ} (F : Z → Space m) (S : Z → ℝ)
    (eps b : ℝ) (D : Space m → ℝ) (md : Measurable D) (h : physicalBounds F S eps D b)
    (z w : Z) (e f : Space m) (he : ‖e‖ ≤ eps) (hf : ‖f‖ ≤ eps)
    (same : F z+e = F w+f) (att : 2*b ≤ |S z-S w|) :
    physicalRisk F S eps = b := by
  let E := {r | ∃ D : Space m → ℝ, Measurable D ∧ physicalBounds F S eps D r}
  have mem : b ∈ E := ⟨D,md,h⟩
  change sInf E = b
  apply le_antisymm (csInf_le (show BddBelow E from ⟨0,fun r ⟨_,_,hr⟩ => hr.1⟩) mem)
  apply le_csInf ⟨b,mem⟩
  rintro r ⟨d,_,hr⟩
  have h1 := hr.2 z e he
  have h2 := hr.2 w f hf
  rw [same] at h1
  have triangle := norm_sub_le_norm_sub_add_norm_sub (S z) (d (F w+f)) (S w)
  rw [norm_sub_rev (S z) (d (F w+f))] at triangle
  change 2*b ≤ ‖S z-S w‖ at att
  linarith

#print axioms common_event
#print axioms coupled_equal_if_extreme
end FreshPaperAudit

noncomputable section
namespace FreshPaperAudit
open Paper Paper.Reporting ScalarPrice Set MeasureTheory
open scoped RealInnerProductSpace

theorem minimax_rule_exists_under_original_budgets {n m p : ℕ}
    (v : Fin n → Space n) (a : Fin n → ℝ) (k : Fin n)
    {M ξ ν : ℝ} (hM : 0 < M) (hν : 0 ≤ ν)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let E := recoveryEllipsoid (spectralDeficit v a k) (ellipsoidBeta a k ξ) ξ M
    ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds E O T ν L (VectorRisk.risk E O T ν) := by
  intro E
  let D := spectralDeficit v a k
  let B := ellipsoidBeta a k ξ
  let W := recoveryWeight D B ξ
  let R := recoveryRadius B M
  have hb : 0 < B := ellipsoidBeta_pos .. 
  have hr : 0 < R := by dsimp [R,recoveryRadius]; positivity
  have hw : W.IsPositive := recoveryWeight_positive _ hb.le
  have pd (x : Space n) (hx : x ≠ 0) : 0 < ⟪x,W x⟫ := recoveryWeight_definite _ hb.le hx
  change ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds (recoveryEllipsoid D B ξ M) O T ν L
      (VectorRisk.risk (recoveryEllipsoid D B ξ M) O T ν)
  rw [recoveryEllipsoid_eq_sublevel _ hb.le]
  rcases hν.eq_or_lt with h|h
  · subst ν
    exact ⟨_,(Ellipsoid.zero_noise_decoder W O T hw pd hr).2⟩
  · obtain ⟨u,z,_,_,_,_,good⟩ := Ellipsoid.positive_noise_decoder W O T hw pd hr h
    exact ⟨_,good⟩
#print axioms minimax_rule_exists_under_original_budgets
end FreshPaperAudit
