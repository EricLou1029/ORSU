import Paper.CauchyMoment
import Paper.CubeRisk

/-! The two coordinate inclusions used in the proof of Corollary 11.4. -/
noncomputable section
namespace Paper.CubeRecovery
open ExactLifts SpectralRecovery Threshold ScalarPrice Matrix
variable {s r : ℕ}

theorem schur_cube_upper (B : Mat s r) (small : ∀ j i, |B j i|≤1) : schurPrior B⊆cube s 1 := by
  intro z hz j
  change z.ofLp∈schurBody B at hz
  rw [schurBody_eq_factors] at hz
  obtain ⟨Y,c,hY,hc,eq⟩ := hz
  let v := fun i => B j i*c i
  have coord : (Y*ᵥv) j=z j := by simpa [mulVec,dotProduct,v,mul_left_comm,mul_comm,mul_assoc] using eq j
  have energy : (z j)^2≤∑ i,(v i)^2 := by
    rw [←coord]
    apply (Finset.single_le_sum (f:=fun j => ((Y*ᵥv) j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    simpa using hY v
  have vc : (∑ i,(v i)^2)≤∑ i,(c i)^2 := by
    apply Finset.sum_le_sum; intro i _
    have b : (B j i)^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (small j i) 2
    simpa [v,mul_pow] using mul_le_mul_of_nonneg_right b (sq_nonneg (c i))
  exact le_of_sq_le_sq (by rw [sq_abs]; exact energy.trans (vc.trans hc)) zero_le_one

theorem cauchy_ball_cube (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (i₀ : Fin r) (hz : a i₀=0) :
    Metric.closedBall (0:Space s) 1 ⊆ schurPrior (cauchy g a) ∧ schurPrior (cauchy g a)⊆cube s 1 := by
  refine ⟨fun x hx => ball_subset_schur _ i₀ (fun j => by simp [cauchy,hz,(hg j).ne']) x (by simpa using hx),?_⟩
  apply schur_cube_upper; intro j i
  have den := add_pos_of_pos_of_nonneg (hg j) (ha i)
  rw [cauchy,abs_of_nonneg (div_nonneg (hg j).le den.le),div_le_one den]
  linarith [ha i]

theorem cube_euclidean_radius {x : Space s} (h : x∈cube s 1) : ‖x‖≤Real.sqrt s := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc _ ≤ ∑ _ : Fin s, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
         simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
       _ = _ := by simp
end Paper.CubeRecovery
