import Paper.CauchyGaussian
import Paper.Theorem10_1
import Paper.RescaledTail

/-! The actual Schur body in Hilbert coordinates and its Gaussian moment inequality. -/
noncomputable section
namespace Paper.SpectralRecovery
open Set ScalarPrice ExactLifts GaussianClip MeasureTheory Moment Target
open scoped Pointwise
variable {s r : ℕ}

def schurPrior (D : Mat s r) : Set (Space s) := WithLp.ofLp ⁻¹' schurBody D

theorem schurPrior_gauge (D : Mat s r) (x : Space s) :
    gauge (schurPrior D) x = gauge (schurBody D) x.ofLp := by
  rw [gauge_def',gauge_def']; rfl

theorem schurPrior_geometry (D : Mat s r) (i₀ : Fin r) (h : ∀ j, D j i₀=1) :
    IsCompact (schurPrior D) ∧ Convex ℝ (schurPrior D) ∧ (∀ x ∈ schurPrior D, -x ∈ schurPrior D) ∧
    (interior (schurPrior D)).Nonempty ∧
    (∀ x ∈ schurPrior D, ∀ y : Space s, (∀ i, |y i|≤|x i|) → y ∈ schurPrior D) ∧
    Convex ℝ (coordinateSquares (schurPrior D)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Vec s)).toContinuousLinearEquiv
  have cp : IsCompact (schurBody D) := by rw [schurBody_eq_factors]; exact factors_compact _ zero_le_one zero_le_one
  have so (x : Space s) (hx : x ∈ schurPrior D) (y : Space s) (hy : ∀ i, |y i|≤|x i|) : y∈schurPrior D := by
    change x.ofLp ∈ schurBody D at hx
    change y.ofLp ∈ schurBody D
    rw [schurBody_eq_factors] at hx ⊢
    exact factors_solid _ _ _ hx hy
  have mem : (0 : Space s) ∈ interior (schurPrior D) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one)
    intro x hx
    exact Threshold.ball_subset_schur D i₀ h x (show ‖x‖<1 by simpa using hx).le
  refine ⟨e.toHomeomorph.isCompact_preimage.mpr cp,(schur_convex D).linear_preimage e.toLinearMap,?_,⟨0,mem⟩,so,?_⟩
  · intro x hx; exact so x hx (-x) (fun i => by change |-(x i)| ≤ |x i|; simp)
  · have eq : coordinateSquares (schurPrior D) = (fun z : Vec s => fun i => (z i)^2) '' schurBody D := by
      ext z
      exact ⟨fun ⟨x,hx,he⟩ => ⟨x.ofLp,hx,he⟩,fun ⟨x,hx,he⟩ => ⟨WithLp.toLp 2 x,hx,he⟩⟩
    rw [eq,schurBody_eq_factors]; exact convex_coordinate_squares .. 

theorem schurPrior_gaussian (g : Vec s) (a : Vec r) (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) :
    gaussianGaugeBound (schurPrior (Threshold.cauchy g a)) (psi ‖Threshold.schurMultiplier (Threshold.cauchy g a)‖) := by
  intro μ hμ centered
  let B := Threshold.cauchy g a
  have h := cauchy_gaussian_measure g a hg ha j₀ i₀ hz μ centered
  simp only [schurPrior_gauge]
  have nonneg : 0 ≤ ∫ x : Space s, (gauge (schurBody B) x.ofLp)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have bound := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h)).mpr h
  rw [Real.sq_sqrt nonneg,mul_pow] at bound
  exact bound
end Paper.SpectralRecovery
