import Paper.ClipGauge
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Covariance rank controls the pointwise size of every coordinate using a
single L² envelope. Only second moments are needed for this step of Theorem 8.1. -/
noncomputable section
namespace Paper.GaussianClip
open MeasureTheory ProbabilityTheory ScalarPrice ExactLifts Matrix Finset Set
open scoped RealInnerProductSpace ENNReal
variable {s r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def synth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : Fin s → H) : (Fin s → ℝ) →ₗ[ℝ] H :=
  { toFun := fun x => ∑ i, x i • f i
    map_add' := fun x y => by simp [add_smul,Finset.sum_add_distrib]
    map_smul' := fun c x => by simp [Finset.smul_sum,smul_smul] }

theorem gram_rank_eq_span {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : Fin s → H) : (Matrix.gram ℝ f).rank = Module.finrank ℝ (Submodule.span ℝ (range f)) := by
  classical
  let G := (Matrix.gram ℝ f).mulVecLin
  let U := synth f
  have hr : U.range = Submodule.span ℝ (range f) := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      change (∑ i, x i • f i) ∈ Submodule.span ℝ (range f)
      apply Submodule.sum_mem; intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨Pi.single i 1,by simp [U,synth,Pi.single_apply,ite_smul]⟩
  have hk : G.ker=U.ker := by
    ext x
    change ((Matrix.gram ℝ f)*ᵥ x=0) ↔ (∑ i, x i • f i)=0
    constructor
    · intro h
      apply (inner_self_eq_zero (𝕜:=ℝ)).mp
      rw [←Matrix.star_dotProduct_gram_mulVec,h,dotProduct_zero]
    · intro h; funext i
      have eq := congrArg (fun y => ⟪f i,y⟫) h
      simpa [Matrix.mulVec,dotProduct,Matrix.gram_apply,inner_sum,real_inner_smul_right,mul_comm] using eq
  have h₁ := G.finrank_range_add_finrank_ker
  have h₂ := U.finrank_range_add_finrank_ker
  rw [hk] at h₁
  change Module.finrank ℝ G.range=_
  rw [←hr]; omega

private theorem sq_integral_of_L2 (f : Lp ℝ 2 P) : (∫ ω, f ω^2 ∂P)=‖f‖^2 := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp [pow_two]

theorem rank_envelope (f : Fin s → Lp ℝ 2 P) :
    ∃ R : Ω → ℝ, MemLp R 2 P ∧ (∀ ω, 0≤R ω) ∧
      (∫ ω, R ω^2 ∂P)=(Matrix.gram ℝ f).rank ∧
      ∀ᵐ ω ∂P, ∀ i, |f i ω| ≤ ‖f i‖*R ω := by
  classical
  let S := Submodule.span ℝ (range f)
  let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let B := stdOrthonormalBasis ℝ S
  let e (i) : Lp ℝ 2 P := (B i).val
  let R (ω : Ω) := Real.sqrt (∑ j, (e j ω)^2)
  have sqR ω : R ω^2=∑ j, (e j ω)^2 := Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  refine ⟨R,?_,fun ω => Real.sqrt_nonneg _,?_,?_⟩
  · apply (memLp_two_iff_integrable_sq (show AEStronglyMeasurable R P from
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum _ (fun j _ =>
          (Lp.aestronglyMeasurable (e j)).pow 2)))).mpr
    simp only [sqR]
    exact integrable_finsetSum _ (fun j _ =>
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (e j))).mp (Lp.memLp _))
  · simp_rw [sqR]; rw [integral_finsetSum _ (fun j _ =>
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (e j))).mp (Lp.memLp _))]
    simp only [sq_integral_of_L2,gram_rank_eq_span]
    have norm (j) : ‖e j‖=1 := B.orthonormal.norm_eq_one j
    simp [norm,S]
  · apply ae_all_iff.mpr; intro i
    let x : S := ⟨f i,Submodule.subset_span (mem_range_self i)⟩
    let a (j) : ℝ := ⟪B j,x⟫
    have expand : (∑ j, a j • e j)=f i := by
      simpa [a,e] using congrArg (fun v:S => v.val) (B.sum_repr' x)
    have ae₁ := Lp.coeFn_finsetSum univ (fun j => a j • e j)
    rw [expand] at ae₁
    have ae₂ := ae_all_iff.mpr (fun j => Lp.coeFn_smul (a j) (e j))
    filter_upwards [ae₁,ae₂] with ω eq he
    have point : f i ω = ∑ j, a j * e j ω := by
      rw [eq]; simp only [Finset.sum_apply]
      apply sum_congr rfl; intro j _; exact he j
    have energy : ∑ j, a j^2 = ‖f i‖^2 := B.sum_sq_inner_right x
    have bound := sum_mul_sq_le_sq_mul_sq univ a (fun j => e j ω)
    rw [energy,←sqR,←point] at bound
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    simpa only [sq_abs,mul_pow] using bound

end Paper.GaussianClip
