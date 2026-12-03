import Paper.HilbertBlocks
import Paper.GaussianRankGauge
import Paper.GaussianCoordinates
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Theorem 8.1 on arbitrary finite real Hilbert direct sums. -/
noncomputable section
namespace Paper.GaussianClip
open HilbertBlocks MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Threshold Set Real
open scoped ENNReal NNReal RealInnerProductSpace
variable {k s r : ℕ} {D : Mat s r}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem triangular_gaussian_coordinates (c : ChainCodes D k) (hk : 0<k)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0) (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) :
    let G := fun ω => gauge (schurBody D) (fun i => X i ω)
    √(∫ ω, (G ω)^2 ∂P) ≤ min (√(Matrix.rank (Matrix.of fun (i j : Fin s) => covariance (X i) (X j) P)))
      (1+2*√(log (K₀*envelopeFactor k))) * gauge (schurBody (TriangularLower.mask k))
         (fun t => √(∫ ω, (rowLengths c (fun i => X i ω) t)^2 ∂P)) := by
  obtain ⟨m,logBound⟩ := triangular_logarithmic c hk X v hX
  obtain ⟨i₀,hi⟩ := c.cols ⟨0,hk⟩
  have rankBound := gaussian_rank_gauge D i₀ (fun j => by simp [c.pattern,hi]) X v hX
  rw [radial_gauge c (stdev v)] at rankBound
  have rEq : rowLengths c (stdev v) = (fun t => √(∫ ω, (rowLengths c (fun i => X i ω) t)^2 ∂P)) := funext (root_mean_block c X v hX)
  rw [rEq] at rankBound
  dsimp only
  rw [←lpNorm_two m.aestronglyMeasurable,min_mul_of_nonneg _ _ (gauge_nonneg _)]
  exact le_min rankBound logBound

variable (E : Fin k → Type*) [∀ t, NormedAddCommGroup (E t)] [∀ t, InnerProductSpace ℝ (E t)]
variable [∀ t, FiniteDimensional ℝ (E t)] [∀ t, MeasurableSpace (E t)] [∀ t, BorelSpace (E t)]

abbrev index := (t : Fin k) × Fin (Module.finrank ℝ (E t))

def blockFrame : OrthonormalBasis (Fin (Fintype.card (index E))) ℝ (PiLp 2 E) :=
  frame (Fintype.equivFin (index E)).symm (fun t => stdOrthonormalBasis ℝ (E t))

/-- The rank of the covariance matrix in the direct-sum orthonormal basis. -/
def blockCovarianceRank (μ : Measure (PiLp 2 E)) : ℕ :=
  Matrix.rank (fun i j => covariance (fun x => (blockFrame E).repr x i)
    (fun x => (blockFrame E).repr x j) μ : Mat (Fintype.card (index E)) (Fintype.card (index E)))

/-- The radial identity and the two branches of the triangular estimate,
for the actual triangular operator body on the given Hilbert spaces. -/
theorem triangular_gaussian [∀ t, Nontrivial (E t)] (hk : 0<k)
    (μ : Measure (PiLp 2 E)) [IsGaussian μ] (centered : ∫ x, x ∂μ=0) :
    (∀ x : PiLp 2 E, gauge (blockBody E) x = gauge (schurBody (TriangularLower.mask k)) (fun t => ‖x t‖)) ∧
    √(∫ x : PiLp 2 E, (gauge (blockBody E) x)^2 ∂μ) ≤
      min (√(blockCovarianceRank E μ)) (1+2*√(log (K₀*envelopeFactor k))) *
        gauge (schurBody (TriangularLower.mask k)) (fun t => √(∫ x : PiLp 2 E, ‖x t‖^2 ∂μ)) := by
  let idx := (Fintype.equivFin (index E)).symm
  let b := fun t => stdOrthonormalBasis ℝ (E t)
  have hd (t) : 0 < Module.finrank ℝ (E t) := Module.finrank_pos_iff.mpr inferInstance
  refine ⟨block_gauge idx hd b,?_⟩
  let u := (blockFrame E).repr
  let X := fun i (x : PiLp 2 E) => u x i
  let L := fun i => (EuclideanSpace.proj (𝕜:=ℝ) i).comp u.toContinuousLinearEquiv.toContinuousLinearMap
  let v := fun i => ((variance (L i) μ).toNNReal)
  have hX (i) : HasLaw (X i) (gaussianReal 0 (v i)) μ := by
    have := FiniteDimensional.complete ℝ (PiLp 2 E)
    have m : (∫ x, L i x ∂μ)=0 := by rw [IsGaussian.integral_dual,centered,map_zero]
    refine ⟨(L i).continuous.aemeasurable,?_⟩
    change μ.map (L i)=_
    rw [IsGaussian.map_eq_gaussianReal,m]
  have est := triangular_gaussian_coordinates (codes idx hd) hk X v hX
  have h₁ (x) : gauge (schurBody (symbol idx)) (fun i => X i x)=gauge (blockBody E) x :=
    (gauge_coordinates idx b x).symm
  have h₂ (x t) : rowLengths (codes idx hd) (fun i => X i x) t = ‖x t‖ := block_lengths idx hd b x t
  dsimp only at est
  simp_rw [h₁,h₂] at est
  exact est
end Paper.GaussianClip
