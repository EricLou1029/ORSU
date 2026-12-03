import Paper.WaveletDepths
import Paper.WaveletMeans
import Paper.CauchyCubeTransfer

/-! The midpoint projection of the triangular Schur body used in the cube construction. -/
noncomputable section
namespace Paper.Wavelet
open Finset ScalarPrice ExactLifts TriangularLower
open scoped RealInnerProductSpace

def cubeProjection (d : ℕ) : Space (2^stages d-1) →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun j => levelMean x.ofLp (chosenLevel j)/denom j)
      map_add' := fun x y => by
        ext j
        change (∑ t, (x (levelRows (chosenLevel j) t)+y (levelRows (chosenLevel j) t)))/_/_=
          levelMean x.ofLp (chosenLevel j)/_+levelMean y.ofLp (chosenLevel j)/_
        simp only [levelMean,sum_add_distrib,add_div]
      map_smul' := fun a x => by
        ext j
        change (∑ t, a*x (levelRows (chosenLevel j) t))/_/_=a*(levelMean x.ofLp (chosenLevel j)/_)
        rw [←mul_sum,levelMean]; ring }

theorem cubeProjection_apply {d : ℕ} (x : Space (2^stages d-1)) (j : Fin d) :
    cubeProjection d x j=levelMean x.ofLp (chosenLevel j)/denom j := rfl

theorem norm_cubeProjection (d : ℕ) : ‖cubeProjection d‖≤1/256 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  let E := rowEnergy x.ofLp
  have term (j : Fin d) : (cubeProjection d x j)^2≤(1/256:ℝ)^2*E (chosenLevel j) := by
    rw [cubeProjection_apply,div_pow]
    have le := mean_energy x.ofLp (chosenLevel j)
    have p := denom_pos j
    apply (div_le_div_of_nonneg_right le (sq_nonneg _)).trans
    rw [div_eq_inv_mul]; apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
    rw [show (1/256:ℝ)^2=(256^2:ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (denom_ge j) 2)
  apply (sum_le_sum (fun j _ => term j)).trans
  rw [←mul_sum,←sum_energies x.ofLp]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let e : Fin d ↪ Fin (stages d) := ⟨chosenLevel,chosen_inj⟩
  change (∑ j,E (e j))≤∑ k,E k
  rw [←sum_map (f:=E) univ e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem projection_pairing {d : ℕ} (b : Space d) (x : Space (2^stages d-1)) :
    ⟪b,cubeProjection d x⟫=∑ j,midpointDirection (profileCoeffs b.ofLp) j*x j := by
  rw [inner_coordinates,midpoint_sum]
  simp only [profileCoeffs,sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro j _
  rw [sum_eq_single (chosenLevel j)]
  · simp [cubeProjection_apply]; ring
  · intro k _ hk; simp [Ne.symm hk]
  · simp

theorem projection_outer {d : ℕ} (b : Space d) (z : Space (2^stages d-1))
    (hz : z.ofLp∈schurBody (mask _)) : ⟪b,cubeProjection d z⟫≤∑ j,|b j| := by
  rw [inner_coordinates]; apply sum_le_sum; intro j _
  apply (le_abs_self _).trans; rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left _ (abs_nonneg (b j))).trans_eq (mul_one _)
  rw [cubeProjection_apply,abs_div,abs_of_pos (denom_pos _),div_le_one (denom_pos _)]
  apply (triangular_mean hz (chosenLevel j)).trans_eq
  unfold chosenLevel denom; have p := width_pos j.val
  exact_mod_cast (show 1+(2*blockWidth j.val-1)=2*blockWidth j.val by omega)

/-- In exactly 2^(128·2^d)-1 input dimensions, one map satisfies all four
operator and support estimates simultaneously. -/
theorem triangular_cube_projection (d : ℕ) :
    ∃ P : Space (2^(128*2^d)-1) →L[ℝ] Space d, CubeRecovery.midpointBounds P := by
  change ∃ P : Space (2^stages d-1) →L[ℝ] Space d, CubeRecovery.midpointBounds P
  refine ⟨cubeProjection d,norm_cubeProjection d,?_,fun b z hz => projection_outer b z hz,?_⟩
  · intro b
    obtain ⟨z,hz,low⟩ := midpoint_witness (stages d) (profileCoeffs b.ofLp)
    refine ⟨WithLp.toLp 2 z,hz,?_⟩
    rw [projection_pairing]
    exact (profile_lower b.ofLp).trans low
  · intro b
    have nle : ‖b‖≤∑ j,|b j| := by
      apply le_of_sq_le_sq _ (sum_nonneg (fun _ _ => abs_nonneg _))
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [sq_abs] using sum_sq_le_sq_sum_of_nonneg (s:=univ) (fun (i : Fin d) _ => abs_nonneg (b i))
    apply ((cubeProjection d).adjoint.le_opNorm b).trans
    rw [ContinuousLinearMap.adjoint.norm_map,←one_div_mul_eq_div]
    exact mul_le_mul (norm_cubeProjection d) nle (norm_nonneg _) (by norm_num)
end Paper.Wavelet
