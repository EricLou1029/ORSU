import Paper.Theorem10_4
import Paper.GaussianComparison

/-! A solid product unit ball for a state prior and Euclidean data noise. -/
noncomputable section
namespace Paper.Codimension
open Set Metric ScalarPrice Target
variable {n m : ℕ}

def splitData (n m : ℕ) : Space (n+m) ≃L[ℝ] Space n × Space m :=
  (show Space (n+m) ≃ₗ[ℝ] Space n × Space m from
    { toFun := fun x => (WithLp.toLp 2 (fun i => x (Fin.castAdd m i)),WithLp.toLp 2 (fun j => x (Fin.natAdd n j)))
      invFun := fun x => WithLp.toLp 2 (Fin.addCases (fun i => x.1 i) (fun j => x.2 j))
      left_inv := fun x => by ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [WithLp.toLp]
      right_inv := fun z => by ext <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

def dataBody (C : Set (Space n)) (m : ℕ) : Set (Space (n+m)) :=
  (splitData n m) ⁻¹' (C ×ˢ closedBall (0 : Space m) 1)

private theorem ball_solid (x y : Space m) (h : ∀ i, |y i| ≤ |x i|) : ‖y‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum (fun i _ => (sq_le_sq).mpr (h i))

private theorem ball_squares : Convex ℝ (coordinateSquares (closedBall (0 : Space m) 1)) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  let z : Space m := WithLp.toLp 2 (fun i => Real.sqrt (a*(x i)^2+b*(y i)^2))
  have val (i) : (z i)^2=a*(x i)^2+b*(y i)^2 := Real.sq_sqrt (by positivity)
  refine ⟨z,?_,funext val⟩
  have hxx : ‖x‖^2 ≤ 1 := by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (show ‖x‖ ≤ 1 by simpa using hx)
  have hyy : ‖y‖^2 ≤ 1 := by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (show ‖y‖ ≤ 1 by simpa using hy)
  apply mem_closedBall_zero_iff.mpr
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [val,Finset.sum_add_distrib,←Finset.mul_sum,←EuclideanSpace.real_norm_sq_eq,one_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hxx ha,mul_le_mul_of_nonneg_left hyy hb,hab]

theorem dataBody_geometry {C : Set (Space n)} (hC : IsCompact C) (hc : Convex ℝ C) (h0 : C ∈ nhds 0)
    (solid : ∀ x ∈ C, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) → y ∈ C)
    (hv : Convex ℝ (coordinateSquares C)) (m : ℕ) :
    let D := dataBody C m
    IsCompact D ∧ Convex ℝ D ∧ (interior D).Nonempty ∧
    (∀ x ∈ D, ∀ y : Space (n+m), (∀ i, |y i| ≤ |x i|) → y ∈ D) ∧ Convex ℝ (coordinateSquares D) := by
  intro D
  let e := splitData n m
  have im : D=e.symm '' (C ×ˢ closedBall (0 : Space m) 1) := by
    exact (e.toEquiv.image_symm_eq_preimage _).symm
  refine ⟨im ▸ (hC.prod (isCompact_closedBall _ _)).image e.symm.continuous,
    (hc.prod (convex_closedBall _ _)).linear_preimage e.toLinearMap,⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩,?_,?_⟩
  · have nh := prod_mem_nhds h0 (closedBall_mem_nhds (0 : Space m) zero_lt_one)
    apply e.continuous.continuousAt.preimage_mem_nhds
    rw [map_zero]; exact nh
  · intro x hx y hy
    refine ⟨solid _ hx.1 _ (fun i => hy (Fin.castAdd m i)),?_⟩
    apply mem_closedBall_zero_iff.mpr
    exact (ball_solid _ _ (fun j => hy (Fin.natAdd n j))).trans (mem_closedBall_zero_iff.mp hx.2)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
    let sx := fun z : Space (n+m) => (e z).1
    let sy := fun z : Space (n+m) => (e z).2
    let sq := fun {k : ℕ} (z : Space k) (i : Fin k) => (z i)^2
    obtain ⟨u,hu,eu⟩ := hv (show sq (sx x) ∈ coordinateSquares C from ⟨_,hx.1,rfl⟩)
      (show sq (sx y) ∈ coordinateSquares C from ⟨_,hy.1,rfl⟩) ha hb hab
    obtain ⟨v,hv,ev⟩ := ball_squares (show sq (sy x) ∈ coordinateSquares (closedBall (0 : Space m) 1) from ⟨_,hx.2,rfl⟩)
      (show sq (sy y) ∈ coordinateSquares (closedBall (0 : Space m) 1) from ⟨_,hy.2,rfl⟩) ha hb hab
    refine ⟨e.symm (u,v),show e (e.symm (u,v)) ∈ C ×ˢ closedBall (0 : Space m) 1 by simpa using And.intro hu hv,?_⟩
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h := congrFun eu j
      change (u j)^2=a*(x (Fin.castAdd m j))^2+b*(y (Fin.castAdd m j))^2 at h
      simpa [e,splitData] using h
    · have h := congrFun ev j
      change (v j)^2=a*(x (Fin.natAdd n j))^2+b*(y (Fin.natAdd n j))^2 at h
      simpa [e,splitData] using h
end Paper.Codimension
