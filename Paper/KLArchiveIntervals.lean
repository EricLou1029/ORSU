import Paper.KLArchiveFinal
import Paper.ReportingInterval

/-! The Gaussian archive and the simultaneous scalar intervals of Appendix I. -/
noncomputable section
namespace Paper.GaussianArchive
open MeasureTheory ProbabilityTheory Real Set Paper.KLCovariance ScalarPrice Reporting
open scoped RealInnerProductSpace NNReal

/-- The numerical input to a scalar report: weight, ellipsoid radius, observation radius,
tail bound, state bound, observation map, observed datum and scalar target. -/
abbrev ScalarIntervalData (d m : ℕ) :=
  {W : Endom d // W.IsSymmetric ∧ ∀ v : Space d, v ≠ 0 → 0 < ⟪v,W v⟫} ×
  ℝ≥0 × ℝ × ℝ × ℝ≥0 × (Space d →L[ℝ] Space m) × Space m × (Space d →L[ℝ] ℝ)

namespace ScalarIntervalData
variable {d m : ℕ}
instance (priority := 2000) instMeasurableSpace : MeasurableSpace (ScalarIntervalData d m) := borel _
instance (priority := 2000) instBorelSpace : BorelSpace (ScalarIntervalData d m) := ⟨rfl⟩
abbrev W (p : ScalarIntervalData d m) := p.1.val
abbrev R (p : ScalarIntervalData d m) : ℝ := p.2.1
abbrev ν (p : ScalarIntervalData d m) := p.2.2.1
abbrev κ (p : ScalarIntervalData d m) := p.2.2.2.1
abbrev M (p : ScalarIntervalData d m) : ℝ := p.2.2.2.2.1
abbrev O (p : ScalarIntervalData d m) := p.2.2.2.2.2.1
abbrev y (p : ScalarIntervalData d m) := p.2.2.2.2.2.2.1
abbrev ℓ (p : ScalarIntervalData d m) := p.2.2.2.2.2.2.2

def fiber (p : ScalarIntervalData d m) : Set (Space d) :=
  {z | ⟪z,p.W z⟫ ≤ p.R^2} ∩ {z | ‖p.O z-p.y‖ ≤ p.ν}

/-- The actual enlarged extremal interval, including the prescribed empty-fiber fallback. -/
def exactEndpoints (I : IntervalReport (ScalarIntervalData d m)) : Prop :=
  ∀ p, p.M ≠ 0 →
    ((p.fiber.Nonempty → ∃ lo hi : ℝ, IsLeast (p.ℓ '' p.fiber) lo ∧ IsGreatest (p.ℓ '' p.fiber) hi ∧
      I.lower p = lo - ‖p.ℓ‖*p.κ ∧ I.upper p = hi + ‖p.ℓ‖*p.κ ∧
      I.halfWidth p ≤ VectorRisk.risk {z : Space d | ⟪z,p.W z⟫ ≤ p.R^2} p.O p.ℓ p.ν + ‖p.ℓ‖*p.κ) ∧
     (¬p.fiber.Nonempty → I.lower p = -(p.M*‖p.ℓ‖) ∧ I.upper p = p.M*‖p.ℓ‖))

def ofFrame (v : Fin d → Space d) (a : Fin d → ℝ) (k : Fin d) (ξ : ℝ)
    (M : ℝ≥0) (κ ε : ℝ) (O : Space d →L[ℝ] Space m) (y : Space m) (ℓ : Space d →L[ℝ] ℝ) :
    ScalarIntervalData d m :=
  let D := spectralDeficit v a k
  let B := ellipsoidBeta a k ξ
  have hb := (ellipsoidBeta_pos a k ξ).le
  (⟨recoveryWeight D B ξ, (recoveryWeight_positive D hb).isSymmetric,
    fun _ h => recoveryWeight_definite D hb h⟩,
   ⟨recoveryRadius B M, mul_nonneg M.coe_nonneg (Real.sqrt_nonneg _)⟩,
   ε+‖O‖*κ, κ, M, O, y, ℓ)

def zeroWhenBoundZero (I : IntervalReport (ScalarIntervalData d m)) :
    IntervalReport (ScalarIntervalData d m) := by
  classical
  let Z := {p : ScalarIntervalData d m | M p = 0}
  have hz : MeasurableSet Z := (isClosed_eq (show Continuous (@M d m) by fun_prop) continuous_const).measurableSet
  exact {
    lower := Z.piecewise 0 I.lower
    upper := Z.piecewise 0 I.upper
    measurable_lower := Measurable.piecewise hz measurable_const I.measurable_lower
    measurable_upper := Measurable.piecewise hz measurable_const I.measurable_upper }

theorem zeroWhenBoundZero_lower (I : IntervalReport (ScalarIntervalData d m)) (p : ScalarIntervalData d m) :
    (zeroWhenBoundZero I).lower p = if p.M=0 then 0 else I.lower p := by
  classical
  change (if p.M=0 then 0 else I.lower p) = _
  rfl

theorem zeroWhenBoundZero_upper (I : IntervalReport (ScalarIntervalData d m)) (p : ScalarIntervalData d m) :
    (zeroWhenBoundZero I).upper p = if p.M=0 then 0 else I.upper p := by
  classical
  change (if p.M=0 then 0 else I.upper p) = _
  rfl
end ScalarIntervalData

variable {Ω J : Type*} [MeasurableSpace Ω] {n d m : ℕ}

/-- The known-mean Gaussian sample and the physical bounds imply one common event for
all candidate ranks and scalar experiments, including a candidate selected from the data. -/
theorem gaussian_sample_simultaneous_intervals (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → Space d) (hn : 0 < n) (meas : ∀ i, Measurable (X i))
    (g : ∀ i, HasGaussianLaw (X i) P) (center : ∀ i, ∫ ω, X i ω ∂P = 0)
    (ind : iIndepFun X P) (C : Endom d)
    (cov : ∀ i (u v : Space d), ⟪v,C u⟫ =
      covariance (fun ω => ⟪u,X i ω⟫) (fun ω => ⟪v,X i ω⟫) P)
    {S R α β ξ : ℝ} (scale : ‖C‖ ≤ S) (rank : (∫ ω, ‖X ⟨0,hn⟩ ω‖ ∂P)^2/‖C‖ ≤ R)
    (hα : α ∈ Ioo 0 1) (hξ : 0 < ξ) (radius : tailConstant*S*fourTerms n R (max 1 (-log α)) ≤ ξ)
    {B : Set Ω} (hm : MeasurableSet B) (phys : 1-β ≤ P.real B)
    (k : Ω → J → Fin d) (v w : Ω → J → Fin d → Space d) (a b : Ω → J → Fin d → ℝ)
    (state : Ω → Space d) (M : Ω → J → ℝ≥0) (κ ε : Ω → J → ℝ)
    (O : Ω → J → Space d →L[ℝ] Space m) (y : Ω → J → Space m)
    (ℓ : Ω → J → Space d →L[ℝ] ℝ)
    (model : ∀ ω ∈ B, ∀ j, OrderedFrame C (v ω j) (a ω j) ∧
      OrderedFrame (sampleCovariance X ω) (w ω j) (b ω j) ∧ ‖state ω‖ ≤ M ω j ∧
      ‖state ω - (leadingSpan (v ω j) (k ω j)).starProjection (state ω)‖ ≤ κ ω j ∧
      ‖y ω j - O ω j (state ω)‖ ≤ ε ω j)
    (choose : Ω → J) :
    let A := {ω | ‖sampleCovariance X ω-C‖ ≤ ξ}
    let param := fun ω j => ScalarIntervalData.ofFrame (w ω j) (b ω j) (k ω j) ξ
      (M ω j) (κ ω j) (ε ω j) (O ω j) (y ω j) (ℓ ω j)
    ∃ I : IntervalReport (ScalarIntervalData d m), MeasurableSet (A∩B) ∧
      max 0 (1-α-β) ≤ P.real (A∩B) ∧ (∀ p, p.M = 0 → I.lower p = 0 ∧ I.upper p = 0) ∧
      ScalarIntervalData.exactEndpoints I ∧
      (∀ [MeasurableSpace J], Measurable (fun z : Ω×J => param z.1 z.2) → Measurable choose →
        Measurable (fun ω => I.lower (param ω (choose ω))) ∧ Measurable (fun ω => I.upper (param ω (choose ω))) ∧
        Measurable (fun ω => I.midpoint (param ω (choose ω))) ∧ Measurable (fun ω => I.halfWidth (param ω (choose ω)))) ∧
      ∀ ω∈A∩B,
        let covered (j : J) :=
          let p := param ω j
          let E := recoveryEllipsoid (spectralDeficit (w ω j) (b ω j) (k ω j))
            (ellipsoidBeta (b ω j) (k ω j) ξ) ξ (M ω j)
          ℓ ω j (state ω) ∈ Icc (I.lower p) (I.upper p) ∧
          |I.midpoint p-ℓ ω j (state ω)| ≤ I.halfWidth p ∧
          I.halfWidth p ≤ VectorRisk.risk E (O ω j) (ℓ ω j) (ε ω j + ‖O ω j‖*κ ω j) + ‖ℓ ω j‖*κ ω j
        (∀ j, covered j) ∧ covered (choose ω) := by
  intro A param
  obtain ⟨_,_,contain,mg,pg,_⟩ := gaussian_sample_simultaneous_coverage P X hn meas g center ind C cov
    scale rank hα hξ radius hm phys
  have hd : 0 < d := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact Nat.zero_lt_of_lt (k ω (choose ω)).isLt
  have feasible : ∀ ω ∈ A, ω ∈ B → ∀ j,
      let p := param ω j
      ∃ z : Space d, ⟪z,p.W z⟫ ≤ p.R^2 ∧ ‖p.O z - p.y‖ ≤ p.ν ∧ ‖state ω-z‖ ≤ p.κ := by
    intro ω ha hp j
    obtain ⟨pop,emp,amp,discr,noise⟩ := model ω hp j
    let V := leadingSpan (v ω j) (k ω j)
    let z := V.starProjection (state ω)
    have inz := contain ω ha _ _ pop (k ω j) (M ω j) z (V.starProjection_apply_mem _) ((V.norm_starProjection_apply_le _).trans amp)
    have inE := recoveryEllipsoid_outer (sampleCovariance_positive X ω) emp (k ω j) hξ (M ω j).coe_nonneg inz
    rw [recoveryEllipsoid_eq_sublevel _ (ellipsoidBeta_pos _ _ _).le] at inE
    refine ⟨z,inE,?_,discr⟩
    change ‖O ω j z-y ω j‖ ≤ ε ω j + ‖O ω j‖*κ ω j
    have tr := norm_sub_le_norm_sub_add_norm_sub (O ω j z) (O ω j (state ω)) (y ω j)
    have orient : ‖O ω j z - O ω j (state ω)‖ = ‖O ω j (state ω-z)‖ := by
      rw [map_sub, norm_sub_rev]
    rw [orient, norm_sub_rev (O ω j (state ω))] at tr
    have oe : ‖O ω j (state ω-z)‖ ≤ ‖O ω j‖ * κ ω j :=
      ((O ω j).le_opNorm _).trans (mul_le_mul_of_nonneg_left discr (norm_nonneg _))
    linarith only [tr, noise, oe]
  obtain ⟨_,I,_,_,widthI,emptyI,coverI⟩ := Reporting.ellipsoid_scalar_interval
    (@ScalarIntervalData.W d m) ScalarIntervalData.R ScalarIntervalData.ν ScalarIntervalData.κ
    ScalarIntervalData.M ScalarIntervalData.O ScalarIntervalData.y ScalarIntervalData.ℓ
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))
    (fun p => p.1.property.1) (fun p => p.1.property.2)
    (fun p => p.2.1.coe_nonneg) hd
  let I' := ScalarIntervalData.zeroWhenBoundZero I
  refine ⟨I',mg,pg,?_,?_,?_,?_⟩
  · intro p hp
    simp [I',ScalarIntervalData.zeroWhenBoundZero_lower,ScalarIntervalData.zeroWhenBoundZero_upper,hp]
  · intro p hp
    simp only [I',IntervalReport.halfWidth,ScalarIntervalData.zeroWhenBoundZero_lower,ScalarIntervalData.zeroWhenBoundZero_upper,if_neg hp]
    constructor
    · intro mem
      obtain ⟨lo,hi,low,up,e₁,e₂,bound⟩ := widthI p mem
      exact ⟨lo,hi,low,up,e₁,e₂,bound⟩
    · intro no
      exact ⟨(emptyI p no).1,(emptyI p no).2.1⟩
  · intro _ mp mc
    exact I'.measurable_selected param choose mp mc
  intro ω hω
  suffices all : ∀ j, _ from ⟨all,all (choose ω)⟩
  intro j
  obtain ⟨_,_,amp,discr,_⟩ := model ω hω.2 j
  let p := param ω j
  obtain ⟨z,inz,obs,near⟩ := feasible ω hω.1 hω.2 j
  have mem : z ∈ p.fiber := ⟨inz,obs⟩
  obtain ⟨c,h⟩ := coverI p (state ω) z mem near
  change ℓ ω j (state ω) ∈ Icc (I.lower p) (I.upper p) at c
  change |I.midpoint p - ℓ ω j (state ω)| ≤ I.halfWidth p at h
  obtain ⟨_,_,_,_,_,_,bnd⟩ := widthI p ⟨z,mem⟩
  change ℓ ω j (state ω) ∈ Icc (I'.lower p) (I'.upper p) ∧
    |I'.midpoint p-ℓ ω j (state ω)| ≤ I'.halfWidth p ∧ I'.halfWidth p ≤ _
  have eqE := recoveryEllipsoid_eq_sublevel (spectralDeficit (w ω j) (b ω j) (k ω j))
    (δ := ξ) (M := (M ω j : ℝ)) (ellipsoidBeta_pos (b ω j) (k ω j) ξ).le
  have realBound : I.halfWidth p ≤ VectorRisk.risk
      (recoveryEllipsoid (spectralDeficit (w ω j) (b ω j) (k ω j))
        (ellipsoidBeta (b ω j) (k ω j) ξ) ξ (M ω j))
      (O ω j) (ℓ ω j) (ε ω j+‖O ω j‖*κ ω j) + ‖ℓ ω j‖*κ ω j := by
    rw [eqE]
    exact bnd
  by_cases hz : p.M = 0
  · have xz : state ω = 0 := norm_le_zero_iff.mp (amp.trans_eq hz)
    have nn := (abs_nonneg _).trans (h.trans realBound)
    simpa only [I',IntervalReport.midpoint,IntervalReport.halfWidth,
      ScalarIntervalData.zeroWhenBoundZero_lower,ScalarIntervalData.zeroWhenBoundZero_upper,
      hz,if_true,xz,map_zero,zero_add,sub_zero,zero_div,abs_zero,Set.mem_Icc,le_refl,
      and_self,true_and] using nn
  · simpa only [I',IntervalReport.midpoint,IntervalReport.halfWidth,
      ScalarIntervalData.zeroWhenBoundZero_lower,ScalarIntervalData.zeroWhenBoundZero_upper,
      if_neg hz] using And.intro c ⟨h,realBound⟩

end Paper.GaussianArchive
