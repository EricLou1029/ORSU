import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-! Integration of the deviation bound in Koltchinskii and Lounici,
Corollary 2, equations (2.8)–(2.9). -/
noncomputable section

namespace Paper.KLTailMoments
open MeasureTheory Real Set Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A one-sided normalized exponential tail above one controls every positive real moment. -/
theorem moment_of_unit_exp_tail {f : Ω → ℝ} (hf : AEMeasurable f μ) (hn : 0 ≤ᵐ[μ] f)
    (tail : ∀ t : ℝ, 1 ≤ t → μ.real {ω | t < f ω} ≤ exp (-t))
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω => (f ω)^p) μ ∧
      (∫ ω, (f ω)^p ∂μ) ≤ (exp 1 * p) * Gamma p := by
  have major (t : ℝ) : μ {ω | t < f ω} ≤ ENNReal.ofReal (exp 1 * exp (-t)) := by
    rw [← ofReal_measureReal (μ := μ)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : 1 ≤ t
    · exact (tail t h).trans (le_mul_of_one_le_left (exp_pos _).le (Real.one_le_exp (by norm_num)))
    · apply (show μ.real {ω | t < f ω} ≤ 1 by
          simp).trans
      rw [← exp_add]
      exact Real.one_le_exp (by linarith)
  let g := fun t : ℝ => p * t^(p-1)
  have primitive (x : ℝ) : (∫ t in (0:ℝ)..x, g t) = x^p := by
    rw [show g = (fun t : ℝ => p * t^(p-1)) from rfl, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p-1)), sub_add_cancel,
      Real.zero_rpow hp.ne', sub_zero]
    field_simp
  have gi (t : ℝ) (_ : 0 < t) : IntervalIntegrable g volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p-1)).const_mul p
  have gn : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hp.le (Real.rpow_nonneg (le_of_lt ht) _)
  let F := fun t : ℝ => (exp 1 * p) * (exp (-t) * t^(p-1))
  have integ : IntegrableOn F (Ioi 0) := (GammaIntegral_convergent hp).const_mul _
  have pos : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mul_nonneg (exp_pos _).le hp.le)
      (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _))
  have bound : ∫⁻ ω, ENNReal.ofReal ((f ω)^p) ∂μ ≤
      ENNReal.ofReal ((exp 1 * p) * Gamma p) := by
    have lc := lintegral_comp_eq_lintegral_meas_lt_mul μ hn hf gi gn
    simp_rw [primitive] at lc
    rw [lc, Gamma_eq_integral hp, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal integ pos]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    calc
      _ ≤ ENNReal.ofReal (exp 1 * exp (-t)) * ENNReal.ofReal (g t) :=
        mul_le_mul_left (major t) _
      _ = ENNReal.ofReal (F t) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ exp 1 * exp (-t))]
        congr 1; dsimp [g,F]; ring
  have fp : AEStronglyMeasurable (fun ω => (f ω)^p) μ :=
    (hf.pow_const p).aestronglyMeasurable
  have fpn : 0 ≤ᵐ[μ] (fun ω => (f ω)^p) := hn.mono (fun _ h => rpow_nonneg h p)
  have fi := (lintegral_ofReal_ne_top_iff_integrable fp fpn).mp
    ((lt_of_le_of_lt bound ENNReal.ofReal_lt_top).ne)
  refine ⟨fi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal fi fpn] at bound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound

/-- A constant for converting a universal positive lower bound on effective rank
to a linear tail at the effective-rank scale. -/
def rankFactor (c : ℝ) : ℝ := max 1 (max (√c)⁻¹ c⁻¹)

private theorem four_term_le {r c n t : ℝ} (hc : 0 < c) (hr : c ≤ r) (hn : 0 < n) (ht : 1 ≤ t) :
    max (max (√(r/n)) (r/n)) (max (√(t/n)) (t/n)) ≤
      rankFactor c * max (√(r/n)) (r/n) * t := by
  let q := rankFactor c
  have hq : 1 ≤ q := le_max_left _ _
  have hq0 := zero_le_one.trans hq
  have hq' : max (√c)⁻¹ c⁻¹ ≤ q := le_max_right _ _
  let m := max (√(r/n)) (r/n)
  have mr : r/n ≤ m := le_max_right _ _
  have ms : √(r/n) ≤ m := le_max_left _ _
  have mn : 0 ≤ m := (sqrt_nonneg _).trans ms
  have tp : 0 ≤ t := by linarith
  have sq : √t ≤ t := by
    apply (sq_le_sq₀ (sqrt_nonneg _) tp).mp
    rw [Real.sq_sqrt tp]
    nlinarith [mul_nonneg tp (sub_nonneg.mpr ht)]
  have oneRoot : 1 ≤ q * √r := by
    calc 1 = (√c)⁻¹ * √c := (inv_mul_cancel₀ (sqrt_pos.mpr hc).ne').symm
         _ ≤ _ := mul_le_mul ((le_max_left _ _).trans hq') (sqrt_le_sqrt hr) (sqrt_nonneg _) hq0
  have oneRank : 1 ≤ q * r := by
    calc 1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
         _ ≤ _ := mul_le_mul ((le_max_right _ _).trans hq') hr hc.le hq0
  change max m _ ≤ q*m*t
  have bound := le_mul_of_one_le_left mn hq
  refine max_le (bound.trans (le_mul_of_one_le_right (mul_nonneg hq0 mn) ht)) (max_le ?_ ?_)
  · have h : √t ≤ q * √r * t := sq.trans (le_mul_of_one_le_left tp oneRoot)
    have b := div_le_div_of_nonneg_right h (Real.sqrt_nonneg n)
    rw [Real.sqrt_div tp]
    calc
      _ ≤ (q*√r*t)/√n := b
      _ = q*√(r/n)*t := by rw [Real.sqrt_div (by linarith : 0 ≤ r)]; ring
      _ ≤ _ := by gcongr
  · have h : t ≤ q*r*t := le_mul_of_one_le_left tp oneRank
    calc
      _ ≤ (q*r*t)/n := div_le_div_of_nonneg_right h hn.le
      _ = q*(r/n)*t := by ring
      _ ≤ _ := by gcongr

/-- The integration step from (2.8) to (2.9). Here `s` stands for the universal
tail constant times the population covariance norm. The root of the moment is
bounded by a factor depending only on `p` times the effective-rank rate. -/
theorem moment_of_four_term_tail {f : Ω → ℝ} (hf : AEMeasurable f μ) (fn : 0 ≤ᵐ[μ] f)
    {s r n c : ℝ} (hs : 0 < s) (hc : 0 < c) (hr : c ≤ r) (hn : 0 < n)
    (tail : ∀ t : ℝ, 1 ≤ t →
      μ.real {ω | s * max (max (√(r/n)) (r/n)) (max (√(t/n)) (t/n)) < f ω} ≤ exp (-t))
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω => (f ω)^p) μ ∧
      (∫ ω, (f ω)^p ∂μ)^(1/p) ≤
        (rankFactor c * ((exp 1 * p) * Gamma p)^(1/p)) * s * max (√(r/n)) (r/n) := by
  let m := max (√(r/n)) (r/n)
  have mp : 0 < m := lt_of_lt_of_le (div_pos (by linarith : 0 < r) hn) (le_max_right _ _)
  have qpos : 0 < rankFactor c := zero_lt_one.trans_le (le_max_left _ _)
  let D := rankFactor c*s*m
  have dp : 0 < D := by dsimp [D]; positivity
  let z := fun ω => f ω / D
  have hz : AEMeasurable z μ := hf.div_const D
  have nz : 0 ≤ᵐ[μ] z := fn.mono fun _ h => div_nonneg h dp.le
  have tz (t : ℝ) (ht : 1 ≤ t) : μ.real {ω | t < z ω} ≤ exp (-t) := by
    refine (measureReal_mono (?_ : {ω | t < z ω} ⊆
      {ω | s * max (max (√(r/n)) (r/n)) (max (√(t/n)) (t/n)) < f ω})).trans (tail t ht)
    intro ω h
    have h' := (lt_div_iff₀ dp).mp h
    have a := mul_le_mul_of_nonneg_left (four_term_le hc hr hn ht) hs.le
    change s * max m _ < f ω
    refine a.trans_lt ?_
    dsimp only [D] at h'
    convert h' using 1
    ring
  have pp : 0 < p := by linarith
  obtain ⟨zi, zm⟩ := moment_of_unit_exp_tail hz nz tz pp
  have scaled : (fun ω => (f ω)^p) =ᵐ[μ] (fun ω => D^p * (z ω)^p) := by
    filter_upwards [nz] with ω h
    rw [← mul_rpow dp.le h]
    congr 1
    dsimp [z]; field_simp
  refine ⟨(zi.const_mul (D^p)).congr scaled.symm, ?_⟩
  rw [integral_congr_ae scaled, integral_const_mul, mul_rpow (rpow_nonneg dp.le p)
    (integral_nonneg_of_ae (nz.mono (fun _ h => rpow_nonneg h p))), ← rpow_mul dp.le]
  rw [show p * (1/p) = 1 by field_simp, rpow_one]
  calc
    _ ≤ D * ((exp 1 * p) * Gamma p)^(1/p) := by
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow
        (integral_nonneg_of_ae (nz.mono (fun _ h => rpow_nonneg h p))) zm
        (one_div_nonneg.mpr pp.le)) dp.le
    _ = _ := by dsimp [D,m]; ring

end Paper.KLTailMoments
