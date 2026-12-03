import Paper.Spectrum
import Paper.FiberRisk
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

/-! Simultaneous state, observation and target guarantees from §13 and Appendix I. -/
noncomputable section
namespace Paper.Reporting
open Set ScalarPrice MeasureTheory VectorRisk
open scoped RealInnerProductSpace
variable {n m p : ℕ}

/-- Every nominal leading population space is admitted by the empirical class
on the covariance event, without choosing a tie-breaking eigenframe. -/
theorem population_projection {C A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
    (hc : C.IsPositive) (hf : OrderedFrame C v a) (k : Fin n) {ξ M : ℝ}
    (dist : ‖A-C‖≤ξ) {x : Space n} (hm : ‖x‖≤M) :
    (leadingSpan v k).starProjection x ∈ covarianceClass A k ξ M := by
  let V := leadingSpan v k
  refine ⟨(V.norm_starProjection_apply_le x).trans hm,C,hc,by rwa [norm_sub_rev],v,a,hf,?_⟩
  exact (mem_leadingSpan_iff hf.1 k _).mp (V.starProjection_apply_mem x)

/-- Enlarging the observation radius by the discrepancy at the projected state
gives the stated target error for any decoder achieving its nominal error bound. -/
theorem target_bound {S : Set (Space n)} (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space p) {D : Space m → Space p} {ε κ b : ℝ}
    (hD : bounds S O T (ε+‖O‖*κ) D b) {x v : Space n} (hv : v∈S)
    (diff : ‖x-v‖≤κ) {e : Space m} (noise : ‖e‖≤ε) :
    ‖D (O x+e)-T x‖ ≤ b+‖T‖*κ := by
  have oe : ‖O (x-v)+e‖ ≤ ε+‖O‖*κ := (norm_add_le ..).trans (by
    linarith [(O.le_opNorm (x-v)).trans (mul_le_mul_of_nonneg_left diff (norm_nonneg _))])
  have core := hD.2 v hv _ oe
  rw [map_sub,show O v+(O x-O v+e)=O x+e by abel] at core
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T v) _).trans (add_le_add core (by
    rw [norm_sub_rev,←map_sub]; exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left diff (norm_nonneg _))))

/-- A single good event works for all candidates, hence also for any selection
of a candidate using both the archive and observed data. -/
theorem simultaneous {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A P : Set Ω} (ha : MeasurableSet A) (hp : MeasurableSet P) {α β : ℝ}
    (archive : 1-α ≤ μ.real A) (physical : 1-β ≤ μ.real P)
    (claim : Ω → I → Prop) (all : ∀ ω∈A, ω∈P → ∀ i, claim ω i) (choose : Ω → I) :
    max 0 (1-α-β) ≤ μ.real (A∩P) ∧ ∀ ω∈A∩P, claim ω (choose ω) := by
  refine ⟨max_le (measureReal_nonneg) ?_,fun ω h => all ω h.1 h.2 _⟩
  have h := measureReal_union_le (μ:=μ) Aᶜ Pᶜ
  rw [←compl_inter] at h
  linarith [probReal_add_probReal_compl (μ:=μ) ha,probReal_add_probReal_compl (μ:=μ) hp,
    probReal_add_probReal_compl (μ:=μ) (ha.inter hp)]

/-- The actual extrema of the compatible scalar targets give a certified
interval. Half its width is at most the scalar minimax error plus the discrepancy. -/
theorem scalar_interval {S : Set (Space n)} (hs : IsCompact S)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] ℝ) (ν κ : ℝ) (y : Space m)
    (hn : (S∩{v | ‖y-O v‖≤ν}).Nonempty) :
    ∃ l u : ℝ, IsLeast (T '' (S∩{v | ‖y-O v‖≤ν})) l ∧ IsGreatest (T '' (S∩{v | ‖y-O v‖≤ν})) u ∧
      ((u+‖T‖*κ)-(l-‖T‖*κ))/2 ≤ VectorRisk.risk S O T ν+‖T‖*κ ∧
      ∀ x v : Space n, v∈S → ‖y-O v‖≤ν → ‖x-v‖≤κ →
        T x ∈ Icc (l-‖T‖*κ) (u+‖T‖*κ) ∧ |(l+u)/2-T x|≤(u-l)/2+‖T‖*κ := by
  let F := S∩{v | ‖y-O v‖≤ν}
  have cp : IsCompact F := hs.inter_right (isClosed_le (continuous_const.sub O.continuous).norm continuous_const)
  obtain ⟨v,hv,lo⟩ := cp.exists_isMinOn hn T.continuous.continuousOn
  obtain ⟨w,hw,hi⟩ := cp.exists_isMaxOn hn T.continuous.continuousOn
  refine ⟨T v,T w,⟨⟨v,hv,rfl⟩,?_⟩,⟨⟨w,hw,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩; exact lo hs
  · rintro _ ⟨s,hs,rfl⟩; exact hi hs
  · let z := (2:ℝ)⁻¹ • (w-v)
    have oz : ‖O z‖≤ν := by
      change ‖O ((2:ℝ)⁻¹ • (w-v))‖≤ν
      rw [map_smul,map_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ)⁻¹)]
      have a := norm_sub_le_norm_sub_add_norm_sub (O w) y (O v)
      rw [norm_sub_rev (O w) y] at a
      linarith [show ‖y-O w‖≤ν from hw.2,show ‖y-O v‖≤ν from hv.2]
    have b := ambiguity_le_vector_risk hs O T (h:=z) ⟨w,hw.1,v,hv.1,rfl⟩ oz
    change ‖T ((2:ℝ)⁻¹ • (w-v))‖≤_ at b
    rw [map_smul,map_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ)⁻¹),
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (lo hw))] at b
    linarith
  · intro x s hs ho diff
    have h : ‖T (x-s)‖≤‖T‖*κ := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left diff (norm_nonneg _))
    rw [map_sub,Real.norm_eq_abs,abs_le] at h
    have lower : T v ≤ T s := lo (show s∈F from ⟨hs,ho⟩)
    have upper : T s ≤ T w := hi (show s∈F from ⟨hs,ho⟩)
    exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩⟩
end Paper.Reporting
