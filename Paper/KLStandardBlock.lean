import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Splitting a standard Euclidean Gaussian into rows. The full array has the
Euclidean norm used by finite-dimensional Gaussian concentration. -/
noncomputable section
namespace Paper.KLCovariance
open MeasureTheory ProbabilityTheory Set WithLp

abbrev GaussianBlock (n d : ℕ) := EuclideanSpace ℝ (Fin n × Fin d)

def blockRows {n d : ℕ} (g : GaussianBlock n d) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (fun j => g (i,j))

def flattenRows {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) : GaussianBlock n d :=
  toLp 2 (fun k => g k.1 k.2)

@[simp] theorem blockRows_flattenRows {n d : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    blockRows (flattenRows g) = g := rfl

@[simp] theorem flattenRows_blockRows {n d : ℕ} (g : GaussianBlock n d) :
    flattenRows (blockRows g) = g := rfl

theorem blockRows_norm_sq {n d : ℕ} (g : GaussianBlock n d) :
    ‖g‖^2 = ∑ i, ‖blockRows g i‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  exact Fintype.sum_prod_type (fun k : Fin n × Fin d => (g k)^2)

@[fun_prop] theorem continuous_blockRows (n d : ℕ) : Continuous (@blockRows n d) := by
  unfold blockRows
  fun_prop

@[fun_prop] theorem continuous_flattenRows (n d : ℕ) : Continuous (@flattenRows n d) := by
  unfold flattenRows
  fun_prop

private theorem flattenScalarRows_map (n d : ℕ) (γ : Measure ℝ) [IsProbabilityMeasure γ] :
    (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => γ))).map
        (fun (g : Fin n → Fin d → ℝ) (k : Fin n × Fin d) => g k.1 k.2) =
      Measure.pi (fun _ : Fin n × Fin d => γ) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have eq : (fun (g : Fin n → Fin d → ℝ) (k : Fin n × Fin d) => g k.1 k.2) ⁻¹'
      (univ.pi s) = univ.pi (fun i : Fin n => univ.pi (fun j : Fin d => s (i,j))) := by
    ext g
    simp [Set.mem_pi, Prod.forall]
  rw [eq, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun k : Fin n × Fin d => γ (s k))).symm

theorem flattenRows_measurePreserving (n d : ℕ) :
    MeasurePreserving (@flattenRows n d) (Measure.pi (fun _ : Fin n =>
      stdGaussian (EuclideanSpace ℝ (Fin d)))) (stdGaussian (GaussianBlock n d)) := by
  refine ⟨(continuous_flattenRows n d).measurable,?_⟩
  let γ := gaussianReal 0 1
  let raw := Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => γ))
  let rows := fun (x : Fin n → Fin d → ℝ) i => toLp 2 (x i)
  let flat := fun (g : Fin n → Fin d → ℝ) (k : Fin n × Fin d) => g k.1 k.2
  have row : MeasurePreserving (toLp 2) (Measure.pi (fun _ : Fin d => γ))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have rowMap : raw.map rows = Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (measurePreserving_pi _ _ (fun _ => row)).map_eq
  have flatMap : raw.map flat = Measure.pi (fun _ : Fin n × Fin d => γ) := flattenScalarRows_map n d γ
  rw [← rowMap, Measure.map_map (continuous_flattenRows n d).measurable (by dsimp [rows]; fun_prop)]
  rw [← map_pi_eq_stdGaussian, ← flatMap, Measure.map_map (by fun_prop) (by dsimp [flat]; fun_prop)]
  rfl

theorem blockRows_measurePreserving (n d : ℕ) :
    MeasurePreserving (@blockRows n d) (stdGaussian (GaussianBlock n d))
      (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  refine ⟨(continuous_blockRows n d).measurable,?_⟩
  rw [← (flattenRows_measurePreserving n d).map_eq, Measure.map_map
    (continuous_blockRows n d).measurable (continuous_flattenRows n d).measurable]
  exact Measure.map_id

end Paper.KLCovariance
