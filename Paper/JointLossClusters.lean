import Paper.JointLoss
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The individually sharp cluster constraints preceding Proposition 4.1. -/
noncomputable section
namespace Paper.JointLoss
open Set Metric ScalarPrice
variable {n : ℕ}

/-- The coordinate subspace spanned by both anchors and the tail axes below j. -/
def cluster (j : Fin (n+1)) : Submodule ℝ (Space ((n+1)+2)) where
  carrier := {x | ∀ i, j ≤ i → project _ x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

private def slice (j : Fin (n+1)) (z : Space (n+1)) : Space (n+1) :=
  WithLp.toLp 2 (fun i => if j ≤ i then z i else 0)

private theorem slice_norm (j : Fin (n+1)) (z : Space (n+1)) : ‖slice j z‖^2 = tailSum z.ofLp j := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ i ∈ Finset.Ici j, ((slice j z) i)^2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [slice,Finset.mem_Ici.mpr.mt hi]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [slice,Finset.mem_Ici.mp hi]

private theorem slice_contracts (j : Fin (n+1)) (z : Space (n+1)) : ‖slice j z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [slice_norm,EuclideanSpace.real_norm_sq_eq,tailSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

/-- The squared distance to a cluster is the sum of the squared remaining
tail coordinates. -/
theorem cluster_distance_squared (j : Fin (n+1)) (x : Space ((n+1)+2)) :
    infDist x (cluster j : Set _) ^ 2 = tailSum (project _ x).ofLp j := by
  let z := project _ x
  let w := state 0 0 (slice j z)
  have hw : ‖w‖=‖slice j z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [w,state_norm_sq]
  have h : x-w ∈ cluster j := by
    intro i hi
    simp [w,slice,hi,z]
  have eq : infDist x (cluster j) = ‖slice j z‖ := by
    refine le_antisymm ((infDist_le_dist_of_mem h).trans_eq ?_) ?_
    · rw [dist_eq_norm,sub_sub_cancel,hw]
    · apply (le_infDist ⟨_,h⟩).mpr
      intro y hy
      have e : slice j z = slice j (project _ (x-y)) := by
        apply PiLp.ext
        intro i
        by_cases hi : j ≤ i
        · simp [slice,z,hi,hy i hi]
        · simp [slice,hi]
      rw [e,dist_eq_norm]
      exact (slice_contracts j _).trans (project_norm_le _)
  rw [eq,slice_norm]

/-- Each one of the cluster distance bounds separately attains equality on
an actual covariance witness. -/
theorem sharp_cluster_distance (g : Fin (n+1) → ℝ) {L δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hg0 : δ ≤ g 0) (hg : StrictMono g) (hL : g (Fin.last n)+δ ≤ L) (j : Fin (n+1)) :
    IsGreatest ((fun x => infDist x (cluster j)) '' covarianceClass (nominal L (L-δ) g) 0 δ M)
      (M*δ/g j) := by
  let t := M*δ/g j
  have hg' (i) : δ ≤ g i := hg0.trans (hg.monotone (Fin.zero_le i))
  have hp (i) : 0 < g i := hδ.trans_le (hg' i)
  have ht : 0 < t := div_pos (mul_pos hM hδ) (hp j)
  have hcap (i) : g i ≤ L-δ := by linarith [hg.monotone (Fin.le_last i)]
  have ha : L-(L-δ)=δ := by ring
  have hα := (hp 0).le.trans (hcap 0)
  let z : Space (n+1) := t • (EuclideanSpace.basisFun (Fin (n+1)) ℝ) j
  have hz : ‖z‖=t := by simp [z,norm_smul,abs_of_pos ht,Real.norm_eq_abs]
  have hgz : ‖gapOperator g z‖ ≤ M*δ := by
    change ‖gapOperator g (t • _)‖ ≤ _
    rw [map_smul,show gapOperator g ((EuclideanSpace.basisFun (Fin (n+1)) ℝ) j) = _ from
      Sylvester.diagonal_basis _ g j,norm_smul,norm_smul]
    simp only [Real.norm_eq_abs,abs_of_pos ht,abs_of_pos (hp j),
      (EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.norm_eq_one,mul_one]
    exact (div_mul_cancel₀ _ (hp j).ne').le
  let x := state 0 (Real.sqrt (M^2-‖z‖^2)) z
  have hx := anchored_state hδ hM ha hα hg' hcap hgz
  have hslice : slice j z = z := by
    apply PiLp.ext
    intro i
    by_cases hi : j ≤ i
    · simp [slice,hi]
    · have hij : i ≠ j := fun e => hi (by rw [e])
      simp [slice,hi,z,EuclideanSpace.basisFun_apply,hij]
  refine ⟨⟨x,hx,?_⟩,?_⟩
  · apply (sq_eq_sq₀ infDist_nonneg ht.le).mp
    rw [cluster_distance_squared,show project _ x=z from project_state ..,← slice_norm,hslice,hz]
  · rintro _ ⟨y,hy,rfl⟩
    have hin := relaxation_inclusions g hp hg.monotone (M := M) hδ.le ha
    apply (sq_le_sq₀ infDist_nonneg ht.le).mp
    rw [cluster_distance_squared]
    exact (hin.2 (hin.1 hy)).2 j

end Paper.JointLoss
