import Paper.RankOne
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Exact-cost pinching and the sufficient compatibility test at a simple
separated top eigenvalue (Appendix K). -/
noncomputable section
namespace Paper
open ScalarPrice Set
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom (n+1)} {u : Space (n+1)} {δ : ℝ}

/-- Remove the off-diagonal block with respect to the direction u, at exactly
the cost of its orthogonal residual. -/
theorem rankOne_pinched_candidate (hA : A.IsPositive) (hu : ‖u‖ = 1)
    (hr : ‖rankOneResidual A u‖ ≤ δ) :
    ∃ C : Endom (n+1), C.IsPositive ∧ ‖C-A‖ ≤ δ ∧ C u = ⟪A u,u⟫ • u ∧
      ∀ x, ⟪C x,x⟫ = ⟪u,x⟫^2 * ⟪A u,u⟫ +
        ⟪A (x-⟪u,x⟫ • u), x-⟪u,x⟫ • u⟫ := by
  let U := Submodule.span ℝ ({u} : Set (Space (n+1)))
  let P := U.starProjection
  let Q := U.orthogonal.starProjection
  let c (x : Space (n+1)) := ⟪u,x⟫
  let s := ⟪A u,u⟫
  let b := rankOneResidual A u
  let C := (P.comp (A.comp P)) + (Q.comp (A.comp Q))
  have pos : C.IsPositive := (hA.conj_starProjection U).add (hA.conj_starProjection U.orthogonal)
  have p (x) : P x = c x • u := Submodule.starProjection_unit_singleton ℝ hu x
  have q (x) : Q x = x - c x • u := by rw [Submodule.starProjection_orthogonal_val,p]
  have ortho (x) : ⟪u,Q x⟫ = 0 := by simp [q,c,inner_sub_right,real_inner_smul_right,hu]
  have projb : b = A u - s • u := by
    change Q (A u) = _
    rw [q]
    simp [c,s,real_inner_comm (A u) u]
  have qnorm (x) : (c x)^2 + ‖Q x‖^2 = ‖x‖^2 := by
    rw [q,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
    rw [real_inner_comm u x]
    dsimp [c]
    ring
  have pqform (x) : ⟪C x,x⟫ = (c x)^2*s + ⟪A (Q x), Q x⟫ := by
    change ⟪U.starProjection (A (P x)) + U.orthogonal.starProjection (A (Q x)),x⟫ = _
    have e₁ : ⟪U.starProjection (A (P x)),x⟫ = ⟪A (P x),P x⟫ := U.starProjection_isSymmetric _ _
    have e₂ : ⟪U.orthogonal.starProjection (A (Q x)),x⟫ = ⟪A (Q x),Q x⟫ := U.orthogonal.starProjection_isSymmetric _ _
    rw [inner_add_left,e₁,e₂]
    change ⟪A (P x),P x⟫ + ⟪A (Q x),Q x⟫ = _
    rw [p,map_smul,real_inner_smul_left,real_inner_smul_right]
    dsimp [s]; ring
  have cross (x) : ⟪A u,Q x⟫ = ⟪b,Q x⟫ := by rw [projb,inner_sub_left,real_inner_smul_left,ortho]; ring
  have difference (x) : ⟪(A-C) x,x⟫ = 2*c x*⟪b,Q x⟫ := by
    have dec : c x • u + Q x = x := by rw [q]; abel
    have ha : ⟪A x,x⟫ = (c x)^2*s + 2*c x*⟪b,Q x⟫ + ⟪A (Q x),Q x⟫ := calc
      _ = ⟪A (c x • u + Q x), c x • u + Q x⟫ := congrArg₂ (inner ℝ) (congrArg A dec.symm) dec.symm
      _ = _ := by
        rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
          real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
          hA.inner_left_eq_inner_right (Q x) u,real_inner_comm (A u) (Q x),cross]
        dsimp [s]; ring
    change ⟪A x - C x,x⟫ = _
    rw [inner_sub_left,ha,pqform]; ring
  refine ⟨C,pos,?_,?_,?_⟩
  · rw [norm_sub_rev, ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _
      (hA.isSymmetric.sub pos.isSymmetric)]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simpa [hx] using (norm_nonneg b).trans hr
    change |⟪(A-C) x,x⟫ / ‖x‖^2| ≤ δ
    rw [abs_div,abs_of_nonneg (sq_nonneg ‖x‖),div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx)),
      difference,abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    calc
      _ ≤ 2 * |c x| * (‖b‖*‖Q x‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ ‖b‖ * ((c x)^2+‖Q x‖^2) := by
        have h : 2 * |c x| * ‖Q x‖ ≤ (c x)^2 + ‖Q x‖^2 := by
          nlinarith [sq_nonneg (|c x|-‖Q x‖),sq_abs (c x)]
        nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg b)]
      _ ≤ δ*‖x‖^2 := by rw [qnorm]; exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  · have pu : P u = u := by simp [p,c,hu]
    have qu : Q u = 0 := by simp [q,c,hu]
    change P (A (P u)) + Q (A (Q u)) = _
    rw [pu,qu,map_zero,map_zero,add_zero,p]
    simp [c,real_inner_comm (A u) u]
  · intro x; simpa [q,c,s] using pqform x

private theorem pinched_witness (hA : A.IsPositive) (hu : ‖u‖ = 1)
    (hr : ‖rankOneResidual A u‖ ≤ δ)
    (hcap : ∀ z, ⟪u,z⟫ = 0 → ⟪A z,z⟫ ≤ ⟪A u,u⟫ * ‖z‖^2) :
    u ∈ covarianceClass A 0 δ 1 := by
  obtain ⟨C,hC,hd,he,hp⟩ := rankOne_pinched_candidate hA hu hr
  refine (rankOne_witness_iff hu).mpr ⟨C,hC,hd,_,he,?_⟩
  intro x
  let z := x-⟪u,x⟫ • u
  have hz : ⟪u,z⟫ = 0 := by simp [z,inner_sub_right,real_inner_smul_right,hu]
  have hq : ‖z‖^2 = ‖x‖^2-⟪u,x⟫^2 := by
    rw [show z = x-⟪u,x⟫ • u from rfl,norm_sub_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_eq_abs,hu,mul_one,sq_abs,real_inner_comm u x]; ring
  have hc := hcap z hz
  rw [hq] at hc
  rw [hp]
  change ⟪u,x⟫^2*⟪A u,u⟫ + ⟪A z,z⟫ ≤ _
  linarith

private theorem simple_rayleigh_bound {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}
    {g : ℝ} (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hg : ∀ i ≠ 0, a i ≤ a 0 - g) (x : Space (n+1)) :
    ⟪A x,x⟫ ≤ (a 0-g)*‖x‖^2 + g*⟪v 0,x⟫^2 := by
  classical
  let B := basisOfOrthonormalOfCardEqFinrank hf.1 (by simp)
  have hB : (B : Fin (n+1) → Space (n+1)) = v := coe_basisOfOrthonormalOfCardEqFinrank _ _
  let b := B.toOrthonormalBasis (by simpa [hB] using hf.1)
  have hb : (b : Fin (n+1) → Space (n+1)) = v := (B.coe_toOrthonormalBasis _).trans hB
  have hd i : ⟪A x,b i⟫ * ⟪b i,x⟫ = a i*⟪b i,x⟫^2 := by
    rw [real_inner_comm (b i) (A x),← hA.inner_left_eq_inner_right,congrFun hb i,hf.2.2,
      real_inner_smul_left]
    ring
  rw [← b.sum_inner_mul_inner (A x) x, ← b.sum_sq_inner_right x, Finset.mul_sum,← congrFun hb 0]
  calc
    _ ≤ ∑ i, ((a 0-g)*⟪b i,x⟫^2 + if i=0 then g*⟪b i,x⟫^2 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hd]
      by_cases hi : i = 0
      · subst i; simp; ring_nf; exact le_rfl
      · simpa [hi] using mul_le_mul_of_nonneg_right (hg i hi) (sq_nonneg ⟪b i,x⟫)
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The direction test of Appendix K, with both implications proved from the
covariance definition, for a simple nominal top eigenvalue. -/
theorem simple_rankOne_direction_iff {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}
    {g : ℝ} (hA : A.IsPositive) (hf : OrderedFrame A v a) (hδ : 0 < δ) (hgap : 2*δ < g)
    (hsimple : ∀ i ≠ 0, a i ≤ a 0 - g) (hu : ‖u‖ = 1) :
    u ∈ covarianceClass A 0 δ 1 ↔
      a 0 - ⟪A u,u⟫ ≤ δ ∧ ‖rankOneResidual A u‖ ≤ δ := by
  constructor
  · intro hk
    refine ⟨(rankOne_loss_lt hA hf hδ hgap (fun i => ?_) hu hk).le,rankOne_residual_le hu hk⟩
    by_cases hi : i=0
    · exact Or.inl (congrArg a hi)
    · exact Or.inr (by linarith [hsimple i hi])
  · rintro ⟨hloss,hr⟩
    apply pinched_witness hA hu hr
    intro z hz
    let w := v 0 - ⟪u,v 0⟫ • u
    have hw : ‖w‖^2 = 1-⟪v 0,u⟫^2 := by
      dsimp [w]
      rw [norm_sub_sq_real,hf.1.norm_eq_one,real_inner_smul_right,norm_smul,
        Real.norm_eq_abs,hu,mul_one,sq_abs,real_inner_comm (v 0) u]
      ring
    have hiz : ⟪w,z⟫ = ⟪v 0,z⟫ := by simp [w,inner_sub_left,real_inner_smul_left,hz]
    have hcs : ⟪v 0,z⟫^2 ≤ ‖w‖^2 * ‖z‖^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg ⟪w,z⟫) (abs_real_inner_le_norm w z) 2
      simpa only [sq_abs,hiz,mul_pow] using h
    have hq : g*‖w‖^2 ≤ a 0 - ⟪A u,u⟫ := by
      have h := simple_rayleigh_bound hA hf hsimple u
      rw [hu,one_pow,mul_one] at h
      rw [hw]
      linarith
    have hs := simple_rayleigh_bound hA hf hsimple z
    have hg : 0 ≤ g := by linarith
    have hcs' := (mul_le_mul_of_nonneg_left hcs hg).trans
      (show g*(‖w‖^2*‖z‖^2) ≤ (a 0-⟪A u,u⟫)*‖z‖^2 by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hq (sq_nonneg _))
    nlinarith [mul_le_mul_of_nonneg_right
      (show a 0-g + (a 0-⟪A u,u⟫) ≤ ⟪A u,u⟫ by linarith) (sq_nonneg ‖z‖)]

end Paper
