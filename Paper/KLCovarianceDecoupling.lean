import Paper.KLCovariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Module

/-! Gaussian rotation and symmetrization for the operator norm of the centered
empirical covariance, on a real separable Banach space. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
attribute [local instance 2000] dualTopology operatorTopology

/-- The mixed tensor on test functionals, `u ↦ (u x) • y`. -/
def mixed (x y : E) : StrongDual ℝ E →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ ℝ x).smulRight y

/-- The empirical cross-covariance between two samples. -/
def cross {n : ℕ} (x y : Fin n → E) : StrongDual ℝ E →L[ℝ] E :=
  (n : ℝ)⁻¹ • ∑ i, mixed (x i) (y i)

private theorem observation_smul (c : ℝ) (x : E) :
    observation (c • x) = c^2 • observation x := by
  ext u
  simp only [observation_apply, map_smul, smul_apply, smul_smul]
  congr 1
  change c * u x * c = c ^ 2 * u x
  ring

private theorem polarization (x y : E) :
    observation (x+y) - observation (-x+y) = (2:ℝ) • (mixed x y + mixed y x) := by
  ext u
  change u (x+y) • (x+y) - u (-x+y) • (-x+y) = (2:ℝ) • (u x • y + u y • x)
  rw [map_add, map_add, map_neg]
  module

private theorem rotation_tensor (x y : E) :
    let c := Real.sqrt 2 / 2
    observation (c • x+c • y) - observation (-c • x+c • y) = mixed x y + mixed y x := by
  intro c
  have hc : c^2 * 2 = 1 := by dsimp [c]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [←smul_add, neg_smul, ←smul_neg, ←smul_add, observation_smul, observation_smul]
  ext u
  have e := congrArg (fun A : StrongDual ℝ E →L[ℝ] E => A u) (polarization x y)
  change observation (x+y) u - observation (-x+y) u = (2:ℝ) • (mixed x y u + mixed y x u) at e
  change c^2 • observation (x+y) u - c^2 • observation (-x+y) u = mixed x y u + mixed y x u
  rw [←smul_sub, e, smul_smul, hc, one_smul]

theorem rotated_difference {n : ℕ} (z : (Fin n → E) × (Fin n → E)) :
    let w := ContinuousLinearMap.rotation (Real.pi / 4) z
    empirical w.1 - empirical w.2 = cross z.1 z.2 + cross z.2 z.1 := by
  simp only [ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext u
  simp only [empirical, cross, sub_apply, add_apply, smul_apply, sum_apply, Pi.add_apply, Pi.smul_apply]
  conv_lhs => rw [←smul_sub, ←Finset.sum_sub_distrib]
  conv_rhs => rw [←smul_add, ←Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl (fun i _ => ?_))
  exact congrArg (fun A : StrongDual ℝ E →L[ℝ] E => A u) (rotation_tensor (z.1 i) (z.2 i))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] (μ : Measure E) [IsGaussian μ]

private theorem continuous_pair_distance {S G : Type*} [TopologicalSpace S] [NormedAddCommGroup G]
    {F : S → G} (h : Continuous F) : Continuous (fun z : S × S => ‖F z.1 - F z.2‖) :=
  ((h.comp continuous_fst).sub (h.comp continuous_snd)).norm

private theorem gaussian_sample (n : ℕ) :
    IsGaussian (Measure.pi (fun _ : Fin n => μ)) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hind : iIndepFun (fun i (s : Fin n → E) => s i) ν :=
    iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi (i : Fin n) : HasGaussianLaw (fun s : Fin n → E => s i) ν :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw.hasGaussianLaw
  have hg := (hind.hasGaussianLaw hi).isGaussian_map
  change IsGaussian (ν.map id) at hg
  simpa [ν] using hg

private theorem sample_centered (hμ : ∫ x, x ∂μ = 0) (n : ℕ) :
    ∫ s : Fin n → E, s ∂Measure.pi (fun _ : Fin n => μ) = 0 := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let : IsGaussian ν := gaussian_sample μ n
  ext i
  have h₁ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := ν))
  have h₂ := (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw.integral_eq
  change (∫ s : Fin n → E, s ∂ν) i = 0
  exact h₁.symm.trans (h₂.trans hμ)

/-- Rotation of two independent Gaussian archives replaces the difference of
two empirical second moments by symmetrized cross-covariance, with its exact law. -/
theorem gaussian_rotation_integral (hμ : ∫ x, x ∂μ = 0) (n : ℕ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    (∫ z : (Fin n → E) × (Fin n → E), ‖empirical z.1 - empirical z.2‖ ∂ν.prod ν) =
      ∫ z, ‖cross z.1 z.2 + cross z.2 z.1‖ ∂ν.prod ν := by
  intro ν
  let : IsGaussian ν := gaussian_sample μ n
  let rot := ContinuousLinearMap.rotation (E := Fin n → E) (Real.pi/4)
  have invariant : HasLaw rot (ν.prod ν) (ν.prod ν) :=
    ⟨rot.continuous.aemeasurable, IsGaussian.map_rotation_eq_self (sample_centered μ hμ n) _⟩
  let f := fun z : (Fin n → E) × (Fin n → E) => ‖empirical z.1 - empirical z.2‖
  have hf : Continuous f := continuous_pair_distance (continuous_empirical (E := E) (n := n))
  have eq := invariant.integral_comp hf.aestronglyMeasurable
  refine eq.symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  exact congrArg norm (rotated_difference z)

private theorem symmetrize_integral {S G : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {F : S → G} (hf : Integrable F ν) :
    (∫ s, ‖F s - ∫ a, F a ∂ν‖ ∂ν) ≤ ∫ z, ‖F z.1 - F z.2‖ ∂ν.prod ν := by
  have hpair : Integrable (fun z : S × S => ‖F z.1 - F z.2‖) (ν.prod ν) :=
    ((hf.comp_fst ν).sub (hf.comp_snd ν)).norm
  rw [integral_prod _ hpair]
  apply integral_mono (hf.sub (integrable_const _)).norm hpair.integral_prod_left
  intro s
  have avg : (∫ a, F s - F a ∂ν) = F s - ∫ a, F a ∂ν := by
    rw [integral_sub (integrable_const _) hf, integral_const]; simp
  change ‖F s - ∫ a, F a ∂ν‖ ≤ ∫ a, ‖F s-F a‖ ∂ν
  rw [←avg]
  exact norm_integral_le_integral_norm _

private theorem integrable_test {Ω H G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : Measure Ω} (T : H →L[ℝ] G) {f : Ω → H} (hf : Integrable f P) :
    Integrable (fun x => T (f x)) P := T.integrable_comp hf

private theorem test_integral {Ω H G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {P : Measure Ω} (T : H →L[ℝ] G) {f : Ω → H} (hf : Integrable f P) :
    (∫ x, T (f x) ∂P) = T (∫ x, f x ∂P) := T.integral_comp_comm hf

/-- Dimension-free Gaussian decoupling for the expected covariance deviation:
the right side contains only cross terms of two independent archives. -/
theorem expectation_le_cross (hμ : ∫ x, x ∂μ = 0) {n : ℕ} (hn : 0 < n) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    (∫ x, ‖empirical x - population μ‖ ∂ν) ≤
      ∫ z, ‖cross z.1 z.2 + cross z.2 z.1‖ ∂ν.prod ν := by
  intro ν
  have law (i : Fin n) : HasLaw (fun s : Fin n → E => s i) μ ν :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw
  have hm := IsGaussian.memLp_two_id (μ := μ)
  have avg := integral_empirical μ hm hn (fun i (s : Fin n → E) => s i) law
  have hi := integrable_empirical μ hm (fun i (s : Fin n → E) => s i) law
  change (∫ s, empirical s ∂ν) = population μ at avg
  rw [←gaussian_rotation_integral μ hμ n, ←avg]
  exact symmetrize_integral hi

/-- The same rotation and symmetrization apply after fixed linear tests of the
operator. The target can, in particular, be a finite matrix with the entrywise sup norm. -/
theorem projected_expectation_le_cross {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (T : (StrongDual ℝ E →L[ℝ] E) →L[ℝ] G)
    (hμ : ∫ x, x ∂μ = 0) {n : ℕ} (hn : 0 < n) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    (∫ x, ‖T (empirical x - population μ)‖ ∂ν) ≤
      ∫ z, ‖T (cross z.1 z.2 + cross z.2 z.1)‖ ∂ν.prod ν := by
  intro ν
  let : IsGaussian ν := gaussian_sample μ n
  let rot := ContinuousLinearMap.rotation (E := Fin n → E) (Real.pi/4)
  have invariant : HasLaw rot (ν.prod ν) (ν.prod ν) :=
    ⟨rot.continuous.aemeasurable, IsGaussian.map_rotation_eq_self (sample_centered μ hμ n) _⟩
  have hlaw (i : Fin n) : HasLaw (fun s : Fin n → E => s i) μ ν :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw
  have hi := integrable_empirical μ IsGaussian.memLp_two_id (fun i (s : Fin n → E) => s i) hlaw
  have avg := integral_empirical μ IsGaussian.memLp_two_id hn (fun i (s : Fin n → E) => s i) hlaw
  let F := fun s : Fin n → E => T (empirical s)
  have hiF : Integrable F ν := integrable_test (H := StrongDual ℝ E →L[ℝ] E) T hi
  have havg : ∫ s, F s ∂ν = T (population μ) := by
    change (∫ s, T (empirical s) ∂ν) = _
    exact (test_integral (H := StrongDual ℝ E →L[ℝ] E) T hi).trans (congrArg T avg)
  have sym := symmetrize_integral hiF
  rw [havg] at sym
  let f := fun z : (Fin n → E) × (Fin n → E) => ‖F z.1 - F z.2‖
  have hf : Continuous f := continuous_pair_distance (T.continuous.comp continuous_empirical)
  calc
    _ = ∫ s, ‖F s - T (population μ)‖ ∂ν :=
      integral_congr_ae (ae_of_all _ fun x => congrArg norm (T.map_sub (empirical x) (population μ)))
    _ ≤ ∫ z, f z ∂ν.prod ν := sym
    _ = ∫ z, f (rot z) ∂ν.prod ν := (invariant.integral_comp hf.aestronglyMeasurable).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      change ‖T (empirical (rot z).1) - T (empirical (rot z).2)‖ = _
      have rotEq : empirical (rot z).1 - empirical (rot z).2 =
          cross z.1 z.2 + cross z.2 z.1 := rotated_difference z
      change ‖T (empirical (rot z).1) - T (empirical (rot z).2)‖ =
        ‖T (cross z.1 z.2 + cross z.2 z.1)‖
      rw [← rotEq]
      exact congrArg norm (T.map_sub (empirical (rot z).1) (empirical (rot z).2)).symm

end Paper.KLCovariance
