import Paper.Model
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Rank-one compatibility, Appendix K. Ordered eigenbases are allowed to rotate
inside a tied top eigenspace. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace

variable {n : ℕ} {A C : Endom (n+1)} {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}

private theorem orthobasis_of_frame (hv : Orthonormal ℝ v) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)), (b : Fin (n+1) → Space (n+1)) = v := by
  let B := basisOfOrthonormalOfCardEqFinrank hv (by simp)
  have hB : (B : Fin (n+1) → Space (n+1)) = v := coe_basisOfOrthonormalOfCardEqFinrank _ _
  refine ⟨B.toOrthonormalBasis (by simpa [hB] using hv),?_⟩
  simpa using hB

/-- The ordered first eigenvalue bounds all Rayleigh quotients of the witnessed covariance. -/
theorem orderedFrame_rayleigh (hC : C.IsPositive) (hf : OrderedFrame C v a) (x : Space (n+1)) :
    ⟪C x,x⟫ ≤ a 0 * ‖x‖^2 := by
  classical
  obtain ⟨b,rfl⟩ := orthobasis_of_frame hf.1
  have he i : ⟪b i,C x⟫ = a i * ⟪b i,x⟫ := by
    rw [← hC.inner_left_eq_inner_right, hf.2.2, real_inner_smul_left]
  rw [← b.sum_inner_mul_inner (C x) x, ← b.sum_sq_inner_right x, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [real_inner_comm (b i) (C x),he i]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hf.2.1 (Fin.zero_le i))) (sq_nonneg ⟪b i,x⟫)]

/-- Exactly the top-eigenvector witness condition, on the unit sphere, for the
rank-one covariance model at amplitude one. -/
theorem rankOne_witness_iff {u : Space (n+1)} {δ : ℝ} (hu : ‖u‖ = 1) :
    u ∈ covarianceClass A 0 δ 1 ↔
      ∃ C : Endom (n+1), C.IsPositive ∧ ‖C-A‖ ≤ δ ∧ ∃ lam : ℝ,
        C u = lam • u ∧ ∀ x, ⟪C x,x⟫ ≤ lam * ‖x‖^2 := by
  classical
  constructor
  · rintro ⟨_,C,hC,hd,v,a,hf,huv⟩
    refine ⟨C,hC,hd,a 0,?_,orderedFrame_rayleigh hC hf⟩
    obtain ⟨b,rfl⟩ := orthobasis_of_frame hf.1
    have hrep := b.sum_repr' u
    rw [Finset.sum_eq_single 0 (fun i _ hi => by
      rw [huv i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)), zero_smul]) (by simp)] at hrep
    calc
      C u = C (⟪b 0,u⟫ • b 0) := congrArg C hrep.symm
      _ = a 0 • (⟪b 0,u⟫ • b 0) := by rw [map_smul,hf.2.2,smul_comm]
      _ = a 0 • u := by rw [hrep]
  · rintro ⟨C,hC,hd,lam,heu,hbound⟩
    have hS := hC.toLinearMap.isSymmetric
    have hdim : Module.finrank ℝ (Space (n+1)) = n+1 := finrank_euclideanSpace_fin
    let b := hS.eigenvectorBasis hdim
    let a := hS.eigenvalues hdim
    have hev (i) : C (b i) = a i • b i := hS.apply_eigenvectorBasis hdim i
    have hf : OrderedFrame C b a := ⟨b.orthonormal,hS.eigenvalues_antitone hdim,hev⟩
    have htop : a 0 = lam := by
      apply le_antisymm
      · have h := hbound (b 0)
        simpa [hev,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one] using h
      · have h := orderedFrame_rayleigh hC hf u
        simpa [heu,real_inner_smul_left,real_inner_self_eq_norm_sq,hu] using h
    let w := b 0 - u
    let R := (Submodule.span ℝ ({w}:Set (Space (n+1)))).orthogonal.reflection
    have hR : R (b 0) = u := Submodule.reflection_sub ((b.orthonormal.norm_eq_one _).trans hu.symm)
    have hw : C w = lam • w := by simp [w,hev,htop,heu,smul_sub]
    have form (y : Space (n+1)) : R y = -(2 • (⟪w,y⟫ / ‖w‖^2) • w - y) := by
      rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
      simp
    have comm (y : Space (n+1)) : C (R y) = R (C y) := by
      rw [form,form,map_neg,map_sub,map_nsmul,map_smul,hw,
        ← hC.inner_left_eq_inner_right,hw,real_inner_smul_left]
      module
    have hon : Orthonormal ℝ (fun i => R (b i)) :=
      (R.toLinearIsometry.orthonormal_comp_iff).mpr b.orthonormal
    refine ⟨hu.le,C,hC,hd,fun i => R (b i),a,⟨hon,hf.2.1,fun i => ?_⟩,fun i hi => ?_⟩
    · rw [comm,hev,map_smul]
    · rw [← hR]
      exact (orthonormal_iff_ite.mp hon i 0).trans (if_neg (ne_of_gt hi))

/-- Orthogonal residual of a unit direction. -/
def rankOneResidual (A : Endom (n+1)) (u : Space (n+1)) :=
  (Submodule.span ℝ ({u}:Set (Space (n+1)))).orthogonal.starProjection (A u)

theorem rankOne_residual_le {δ : ℝ} {u : Space (n+1)}
    (hu : ‖u‖ = 1) (hk : u ∈ covarianceClass A 0 δ 1) : ‖rankOneResidual A u‖ ≤ δ := by
  obtain ⟨C,_,hd,lam,heu,_⟩ := (rankOne_witness_iff hu).mp hk
  let Q := (Submodule.span ℝ ({u}:Set (Space (n+1)))).orthogonal
  have hqu : Q.starProjection u = 0 := by
    simp [Q,Submodule.starProjection_orthogonal_val,Submodule.starProjection_unit_singleton ℝ hu,hu]
  calc
    ‖rankOneResidual A u‖ = ‖Q.starProjection ((A-C) u)‖ := by
      change ‖Q.starProjection (A u)‖ = ‖Q.starProjection (A u - C u)‖
      rw [map_sub,heu,map_smul,hqu,smul_zero,sub_zero]
    _ ≤ ‖(A-C) u‖ := Q.norm_starProjection_apply_le _
    _ ≤ ‖A-C‖ * ‖u‖ := (A-C).le_opNorm _
    _ ≤ δ := by simpa [hu,norm_sub_rev A C] using hd

/-- Spectral-gap moment inequality for the deficit from the top eigenvalue. -/
private theorem gap_moment (hA : A.IsPositive) (hf : OrderedFrame A v a) {g : ℝ}
    (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0 - a i) (u : Space (n+1)) :
    g * ⟪a 0 • u - A u,u⟫ ≤ ‖a 0 • u - A u‖^2 := by
  obtain ⟨b,rfl⟩ := orthobasis_of_frame hf.1
  let w := a 0 • u - A u
  have wcoef i : ⟪b i,w⟫ = (a 0 - a i) * ⟪b i,u⟫ := by
    dsimp [w]
    rw [inner_sub_right,real_inner_smul_right,← hA.inner_left_eq_inner_right,hf.2.2,
      real_inner_smul_left,sub_mul]
  change g*⟪w,u⟫ ≤ ‖w‖^2
  rw [← b.sum_inner_mul_inner w u, ← b.sum_sq_inner_right w, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_comm (b i) w,wcoef]
  rcases hgap i with h | h
  · simp [h]
  · have hd := sub_nonneg.mpr (hf.2.1 (Fin.zero_le i))
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hd) (sq_nonneg ⟪b i,u⟫)]

/-- A compatible unit vector at a separated positive-radius top cluster has
Rayleigh loss strictly smaller than the perturbation radius. -/
theorem rankOne_loss_lt {δ g : ℝ} {u : Space (n+1)} (hA : A.IsPositive)
    (hf : OrderedFrame A v a) (hδ : 0 < δ) (hg : 2*δ < g)
    (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0 - a i) (hu : ‖u‖ = 1)
    (hk : u ∈ covarianceClass A 0 δ 1) : a 0 - ⟪A u,u⟫ < δ := by
  obtain ⟨C,_,hd,lam,heu,hcap⟩ := (rankOne_witness_iff hu).mp hk
  let w := a 0 • u - A u
  let t := a 0 - lam
  let q := a 0 - ⟪A u,u⟫
  have hin : ⟪w,u⟫ = q := by
    simp [w,q,inner_sub_left,real_inner_smul_left,hu]
  have hm : g*q ≤ ‖w‖^2 := hin ▸ gap_moment hA hf hgap u
  have hoff (x) (hx : ‖x‖ = 1) : ‖(C-A) x‖ ≤ δ :=
    ((C-A).le_opNorm x).trans (by simpa [hx] using hd)
  have hv := hf.1.norm_eq_one 0
  have ht : t ≤ δ := by
    have h := (abs_real_inner_le_norm ((C-A) (v 0)) (v 0)).trans
      (mul_le_mul_of_nonneg_right (hoff (v 0) hv) (norm_nonneg _))
    simp only [sub_apply,inner_sub_left,hf.2.2,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at h
    have hc := hcap (v 0)
    rw [hv,one_pow,mul_one] at hc
    dsimp [t]
    linarith [(abs_le.mp h).1]
  have hw : w - t • u = (C-A) u := by
    change a 0 • u - A u - (a 0-lam) • u = C u - A u
    rw [heu]
    module
  have hsq : ‖w-t • u‖^2 ≤ δ^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hw ▸ hoff u hu) 2
  rw [norm_sub_sq_real,real_inner_smul_right,hin,norm_smul,hu,mul_one,Real.norm_eq_abs,
    sq_abs] at hsq
  change q < δ
  by_contra! h
  have hgt : 0 < g-2*t := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hgt.le, mul_pos hδ (sub_pos.mpr hg),
    sq_nonneg (δ-t)]

end Paper
