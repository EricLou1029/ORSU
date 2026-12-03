import Paper.Ellipsoid
import Paper.WeightedSylvester
import Paper.OptimalMultiplierSelection
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Operator-norm Tikhonov limit for the actual rectangular Moore–Penrose inverse in Appendix I. -/
noncomputable section
namespace Paper.Ellipsoid
open Filter ScalarPrice Sylvester
open scoped Topology RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem tikhonov_limit (B : E →L[ℝ] F) :
    Tendsto (fun j : ℕ => (B.adjoint.comp B + (j:ℝ)⁻¹ • ContinuousLinearMap.id ℝ E).inverse.comp B.adjoint)
      atTop (𝓝 (pinv B)) := by
  classical
  let H := B.adjoint.comp B
  have pos : H.IsPositive := B.isPositive_adjoint_comp_self
  let b := pos.isSymmetric.eigenvectorBasis rfl
  let g := pos.isSymmetric.eigenvalues rfl
  have val (i) : H (b i)=g i • b i := pos.isSymmetric.apply_eigenvectorBasis rfl i
  have gp (i) : 0≤g i := pos.toLinearMap.nonneg_eigenvalues rfl i
  let A := fun t : ℝ => H+t • ContinuousLinearMap.id ℝ E
  have av (t i) : A t (b i)=(g i+t) • b i := by change H (b i)+t • b i=_; rw [val,add_smul]
  have inv (t : ℝ) (ht : 0<t) : (A t).inverse=diagonal b (fun i => (g i+t)⁻¹) := by
    apply ContinuousLinearMap.inverse_eq
    · apply ContinuousLinearMap.coe_injective; apply b.toBasis.ext; intro i
      change A t (diagonal b _ (b i))=b i
      rw [diagonal_basis,map_smul,av,smul_smul,inv_mul_cancel₀ (add_pos_of_nonneg_of_pos (gp _) ht).ne',one_smul]
    · apply ContinuousLinearMap.coe_injective; apply b.toBasis.ext; intro i
      change diagonal b _ (A t (b i))=b i
      rw [av,map_smul,diagonal_basis,smul_smul,mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (gp _) ht).ne',one_smul]
  let P := fun i => InnerProductSpace.rankOne ℝ (b i) (B (b i))
  have expand (u : Fin (Module.finrank ℝ E) → ℝ) : (diagonal b u).comp B.adjoint=∑ i,u i • P i := by
    apply ContinuousLinearMap.ext; intro y
    change (∑ i,u i • InnerProductSpace.rankOne ℝ (b i) (b i)) (B.adjoint y)=_
    simp only [P,sum_apply,smul_apply,InnerProductSpace.rankOne_apply,B.adjoint_inner_right]
  have null (i) (z : g i=0) : B (b i)=0 := by
    have e := val i
    rw [z,zero_smul] at e
    exact (show b i∈B.ker from (B.ker_adjoint_comp_self ▸ (show b i∈H.ker from e)))
  have spec : (diagonal b (fun i => (g i)⁻¹)).comp B.adjoint=pinv B := by
    apply ContinuousLinearMap.ext; intro y
    apply b.repr.injective; ext i
    change b.repr (diagonal b _ (B.adjoint y)) i=b.repr (pinv B y) i
    rw [b.repr_apply_apply,b.repr_apply_apply,diagonal_coord,B.adjoint_inner_right]
    by_cases z : g i=0
    · have orth := (Submodule.mem_orthogonal _ _).mp (pinv_mem B y) (b i) (show b i∈B.ker from null i z)
      rw [z,inv_zero,zero_mul,orth]
    · have e : g i*⟪b i,pinv B y⟫=⟪B (b i),y⟫ := by
        rw [←real_inner_smul_left,←val]
        change ⟪B.adjoint (B (b i)),pinv B y⟫=_
        rw [B.adjoint_inner_left,apply_pinv]
        have eq := B.toLinearMap.range.starProjection_isSymmetric (B (b i)) y
        have proj : B.toLinearMap.range.starProjection (B (b i))=B (b i) :=
          Submodule.starProjection_eq_self_iff.mpr ⟨_,rfl⟩
        exact eq.symm.trans (congrArg (fun z : F => ⟪z,y⟫) proj)
      rw [←e,inv_mul_cancel_left₀ z]
  have hz : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have term (i) : Tendsto (fun j : ℕ => (g i+(j:ℝ)⁻¹)⁻¹ • P i) atTop (𝓝 ((g i)⁻¹ • P i)) := by
    by_cases z : g i=0
    · have pz : P i=0 := by simp [P,null i z]
      simp [pz]
    · have t : Tendsto (fun j : ℕ => g i+(j:ℝ)⁻¹) atTop (𝓝 (g i)) := by simpa using tendsto_const_nhds.add hz
      exact (t.inv₀ z).smul tendsto_const_nhds
  rw [←spec,expand]
  apply (tendsto_finsetSum _ (fun i _ => term i)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  change _ = (A (j:ℝ)⁻¹).inverse.comp B.adjoint
  rw [inv _ (by positivity),expand]

/-- The positive regularizations are continuous even at changes in the rank of B. -/
theorem continuous_tikhonov {n m : ℕ} {t : ℝ} (ht : 0<t) :
    Continuous (fun B : Space n →L[ℝ] Space m =>
      (B.adjoint.comp B+t • ContinuousLinearMap.id ℝ (Space n)).inverse.comp B.adjoint) := by
  let A := fun B : Space n →L[ℝ] Space m => B.adjoint.comp B+t • ContinuousLinearMap.id ℝ (Space n)
  have hA : Continuous A := (Reporting.continuous_compose.comp
    (ContinuousLinearMap.adjoint.continuous.prodMk continuous_id)).add continuous_const
  have unit (B : Space n →L[ℝ] Space m) : IsUnit (A B) := by
    have ker : (A B).ker=⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      change A B x=0 at hx
      by_contra hn
      have e : ⟪x,B.adjoint (B x)+t • x⟫=0 := by
        change ⟪x,A B x⟫=0
        rw [hx,inner_zero_right]
      rw [inner_add_right,B.adjoint_inner_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at e
      linarith only [e,sq_nonneg ‖B x‖,mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))]
    have inj := LinearMap.ker_eq_bot.mp ker
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  have hI : Continuous fun B => (A B).inverse := by
    rw [continuous_iff_continuousAt]
    intro B
    obtain ⟨u,hu⟩ := unit B
    have h : ContinuousAt Ring.inverse (A B) := hu ▸ NormedRing.inverse_continuousAt u
    rw [ContinuousLinearMap.ringInverse_eq_inverse] at h
    exact h.comp hA.continuousAt
  exact Reporting.continuous_compose.comp (hI.prodMk ContinuousLinearMap.adjoint.continuous)

/-- The manuscript's pointwise-limit proof of Borel measurability for rectangular maps. -/
theorem measurable_pinv_of_tikhonov {n m : ℕ} [MeasurableSpace (Space n →L[ℝ] Space m)]
    [BorelSpace (Space n →L[ℝ] Space m)] [MeasurableSpace (Space m →L[ℝ] Space n)]
    [BorelSpace (Space m →L[ℝ] Space n)] :
    Measurable (pinv : (Space n →L[ℝ] Space m) → Space m →L[ℝ] Space n) := by
  apply measurable_of_tendsto_metrizable (fun j : ℕ => (continuous_tikhonov
    (n:=n) (m:=m) (t:=((j+1:ℕ):ℝ)⁻¹) (by positivity)).measurable)
  rw [tendsto_pi_nhds]
  intro B
  exact (tikhonov_limit B).comp (tendsto_add_atTop_nat 1)
end Paper.Ellipsoid
