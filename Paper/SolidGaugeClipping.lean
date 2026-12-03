import Paper.TriangularGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! The clipping estimate (eq:orsu-clipped-gauge) for any coordinate-solid
gauge comparable with the triangular gauge in the supplied block bases. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Threshold HilbertBlocks Set Real
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {s r k : ℕ} {D : Mat s r}

private theorem solid_clipping_coordinates [IsProbabilityMeasure P]
    (c : ChainCodes D k) (hk : 0 < k) (γ : Seminorm ℝ (Vec s))
    (solid : ∀ x y : Vec s, (∀ i, |x i| ≤ |y i|) → γ x ≤ γ y)
    {a : ℝ} (ha : 1 ≤ a)
    (upper : ∀ x, γ x ≤ a * gauge (schurBody D) x)
    (lower : ∀ x, gauge (schurBody D) x ≤ a * γ x)
    (X : Fin s → Ω → ℝ) (v : Fin s → ℝ≥0)
    (law : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) {b : ℝ} (hb : 0 ≤ b) :
    let G := fun ω => γ (fun i => X i ω)
    MemLp G 2 P ∧ lpNorm G 2 P ≤
      (b + a^2 * √(K₀ * envelopeFactor k) * exp (-b^2/8)) * γ (stdev v) := by
  let G := fun ω => γ (fun i => X i ω)
  let R := fun ω => gauge (schurBody D) (remainder X v b ω)
  let L : Ω → ℝ := fun _ => b * γ (stdev v)
  obtain ⟨i₀, hi⟩ := c.cols ⟨0, hk⟩
  have ones (j) : D j i₀ = 1 := by simp [c.pattern, hi]
  have cont : Continuous γ := by
    apply Seminorm.continuous (r := 1)
    have op := isOpen_lt ((continuous_const (y := a)).mul (schur_continuous D i₀ ones)) (continuous_const (y := (1:ℝ)))
    exact Filter.mem_of_superset (op.mem_nhds (x := 0) (by simp)) (fun x hx =>
      (γ.mem_ball_zero).mpr ((upper x).trans_lt hx))
  have xm : AEMeasurable (fun ω i => X i ω) P := aemeasurable_pi_lambda _ (fun i => (law i).aemeasurable)
  have gm : AEStronglyMeasurable G P := (cont.measurable.comp_aemeasurable xm).aestronglyMeasurable
  have bound (ω) : ‖G ω‖ ≤ (L + a • R) ω := by
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg γ _)]
    have split : (fun i => X i ω) = clipped X v b ω + remainder X v b ω := by
      funext i; dsimp [clipped, remainder]; ring
    have cl : γ (clipped X v b ω) ≤ γ (b • stdev v) := by
      apply solid
      intro i
      change |clip (b * √(v i)) (X i ω)| ≤ |b * √(v i)|
      rw [abs_of_nonneg (mul_nonneg hb (sqrt_nonneg _)), abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [mul_nonneg hb (sqrt_nonneg (v i:ℝ))]) (min_le_left _ _)⟩
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hb] at cl
    change γ (fun i => X i ω) ≤ _
    rw [split]
    exact (map_add_le_add γ _ _).trans (add_le_add cl (upper _))
  have mR : MemLp R 2 P := (triangular_residual c hk X v law hb).1
  have mL : MemLp L 2 P := memLp_const _
  have m := mL.add (mR.const_smul a)
  refine ⟨m.mono' gm (ae_of_all _ bound), (lpNorm_mono_real m bound).trans ((lpNorm_add_le mL (by norm_num)).trans ?_)⟩
  have l : lpNorm L 2 P = b * γ (stdev v) := by
    dsimp only [L]
    rw [lpNorm_const (by norm_num) (NeZero.ne P), Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb (apply_nonneg γ _))]
    simp
  rw [l, lpNorm_const_smul]
  change b * γ (stdev v) + |a| * lpNorm R 2 P ≤ _
  have ha₀ := zero_le_one.trans ha
  rw [abs_of_nonneg ha₀]
  have factor : 0 ≤ √(K₀ * envelopeFactor k) * exp (-b^2/8) := by positivity
  have rem := (residual_L2 c hk X v law hb).trans (mul_le_mul_of_nonneg_left (lower (stdev v)) factor)
  have ar := mul_le_mul_of_nonneg_left rem ha₀
  change a * lpNorm R 2 P ≤ _ at ar
  nlinarith only [ar]

variable {E : Fin k → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
variable [∀ j, FiniteDimensional ℝ (E j)] [∀ j, Nontrivial (E j)]
variable [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]

/-- The vector t whose coordinates in the supplied block bases are the root
second moments of the corresponding coordinates of X. -/
def blockStdDev (basis : ∀ j, OrthonormalBasis (Fin (Module.finrank ℝ (E j))) ℝ (E j))
    (X : Ω → PiLp 2 E) (P : Measure Ω) : PiLp 2 E :=
  WithLp.toLp 2 fun j => (basis j).repr.symm (WithLp.toLp 2 fun i =>
    √(∫ ω, ((basis j).repr (X ω j) i)^2 ∂P))

/-- Section 8, the general clipped-gauge estimate, in arbitrary orthonormal
coordinates of nonzero finite-dimensional real Hilbert blocks. Solidity is
coordinatewise monotonicity of γ in absolute value. The constants, the
Gaussian law, and all nonnegative clipping thresholds are as in the source. -/
theorem solid_gauge_clipping (hk : 0 < k)
    (basis : ∀ j, OrthonormalBasis (Fin (Module.finrank ℝ (E j))) ℝ (E j))
    (γ : Seminorm ℝ (PiLp 2 E))
    (solid : ∀ x y : PiLp 2 E,
      (∀ j i, |(basis j).repr (x j) i| ≤ |(basis j).repr (y j) i|) → γ x ≤ γ y)
    {a : ℝ} (ha : 1 ≤ a)
    (lower : ∀ x, a⁻¹ * gauge (blockBody E) x ≤ γ x)
    (upper : ∀ x, γ x ≤ a * gauge (blockBody E) x)
    (X : Ω → PiLp 2 E) (hX : HasGaussianLaw X P) (centered : ∫ ω, X ω ∂P = 0)
    {b : ℝ} (hb : 0 ≤ b) :
    MemLp (fun ω => γ (X ω)) 2 P ∧ lpNorm (fun ω => γ (X ω)) 2 P ≤
      (b + a^2 * √(K₀ * envelopeFactor k) * exp (-b^2/8)) * γ (blockStdDev basis X P) := by
  let _ := hX.isProbabilityMeasure
  let _ := FiniteDimensional.complete ℝ (PiLp 2 E)
  let idx := (Fintype.equivFin (index E)).symm
  let u := (frame idx basis).repr
  let e := (WithLp.linearEquiv 2 ℝ (Vec (Fintype.card (index E)))).symm.trans u.symm.toLinearEquiv
  let hd (j : Fin k) : 0 < Module.finrank ℝ (E j) := Module.finrank_pos_iff.mpr inferInstance
  have coord (z : Vec (Fintype.card (index E))) : (u (e z)).ofLp = z :=
    congrArg WithLp.ofLp (u.apply_symm_apply _)
  have body (z) : gauge (blockBody E) (e z) = gauge (schurBody (symbol idx)) z :=
    (gauge_coordinates idx basis (e z)).trans (congrArg _ (coord z))
  have mono (z w : Vec (Fintype.card (index E))) (h : ∀ i, |z i| ≤ |w i|) : γ (e z) ≤ γ (e w) := by
    apply solid
    intro j i
    rw [←frame_symm idx basis (e z) j i, ←frame_symm idx basis (e w) j i]
    change |(u (e z)).ofLp (idx.symm ⟨j,i⟩)| ≤ |(u (e w)).ofLp (idx.symm ⟨j,i⟩)|
    rw [coord, coord]
    exact h _
  let L i := (EuclideanSpace.proj (𝕜:=ℝ) i).comp u.toContinuousLinearEquiv.toContinuousLinearMap
  let Y i := fun ω => L i (X ω)
  let v i : ℝ≥0 := ⟨∫ ω, (Y i ω)^2 ∂P, integral_nonneg (fun ω => sq_nonneg _)⟩
  have law i : HasLaw (Y i) (gaussianReal 0 (v i)) P := by
    have gy := hX.map_fun (L i)
    have mean : (∫ ω, Y i ω ∂P) = 0 := by
      change (∫ ω, L i (X ω) ∂P) = 0
      rw [(L i).integral_comp_comm hX.integrable, centered, map_zero]
    have var : variance (Y i) P = v i := by
      rw [variance_eq_integral gy.aemeasurable, mean]
      simp only [sub_zero]
      rfl
    exact ⟨gy.aemeasurable, by rw [gy.map_eq_gaussianReal, mean, var, Real.toNNReal_coe]⟩
  have ha₀ := zero_lt_one.trans_le ha
  have lower' (z) : gauge (schurBody (symbol idx)) z ≤ a * γ (e z) := by
    rw [←body]
    simpa only [←mul_assoc, mul_inv_cancel₀ ha₀.ne', one_mul] using
      mul_le_mul_of_nonneg_left (lower (e z)) ha₀.le
  obtain ⟨mem,bd⟩ := solid_clipping_coordinates (codes idx hd) hk (γ.comp e.toLinearMap)
    mono ha (fun z => (upper (e z)).trans_eq (congrArg (a * ·) (body z))) lower' Y v law hb
  have undo (ω) : e (fun i => Y i ω) = X ω := u.symm_apply_apply _
  have std : e (stdev v) = blockStdDev basis X P := by
    apply u.injective
    ext i
    change (u (e (stdev v))).ofLp i = _
    rw [coord, frame_apply]
    change √(∫ ω, (Y i ω)^2 ∂P) = ((basis (idx i).1).repr ((basis (idx i).1).repr.symm _)) (idx i).2
    rw [LinearIsometryEquiv.apply_symm_apply]
    change √(∫ ω, (u (X ω) i)^2 ∂P) = _
    simp_rw [show ∀ ω, u (X ω) i = (basis (idx i).1).repr (X ω (idx i).1) (idx i).2 from
      fun ω => frame_apply idx basis (X ω) i]
  change MemLp (fun ω => γ (e (fun i => Y i ω))) 2 P at mem
  change lpNorm (fun ω => γ (e (fun i => Y i ω))) 2 P ≤ _ * γ (e (stdev v)) at bd
  simpa only [undo, std] using And.intro mem bd

end Paper.GaussianClip

