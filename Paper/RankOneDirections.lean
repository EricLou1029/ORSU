import Paper.RankOnePinch
import Paper.Spectrum

/-! The compatibility test in Appendix K, including repeated top eigenvalues. -/
noncomputable section
namespace Paper
open ScalarPrice Set
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom (n+1)} {u : Space (n+1)} {δ : ℝ}

private theorem block_witness (W : Submodule ℝ (Space (n+1))) {τ : ℝ}
    (hA : A.IsPositive) (hu : ‖u‖ = 1) (huW : u ∈ Wᗮ)
    (hew : ∀ w ∈ W, A w = τ • w) (hcost : |τ - ⟪A u,u⟫| ≤ δ)
    (hr : ‖rankOneResidual A u‖ ≤ δ)
    (hcap : ∀ z ∈ Wᗮ, ⟪u,z⟫ = 0 → ⟪A z,z⟫ ≤ ⟪A u,u⟫ * ‖z‖^2) :
    u ∈ covarianceClass A 0 δ 1 := by
  obtain ⟨C,hC,hd,he,hf⟩ := rankOne_pinched_candidate hA hu hr
  let s := ⟪A u,u⟫
  let P := W.starProjection
  let Q := W.orthogonal.starProjection
  let X := s • P + Q.comp (C.comp Q)
  have qr (x) : ‖P x‖^2 + ‖Q x‖^2 = ‖x‖^2 := (W.norm_sq_eq_add_norm_sq_starProjection x).symm
  have hpin (x) : ⟪P x,x⟫ = ‖P x‖^2 := W.re_inner_starProjection_eq_normSq x
  have xp (x) : ⟪X x,x⟫ = s*‖P x‖^2 + ⟪C (Q x),Q x⟫ := by
    change ⟪s • P x + Q (C (Q x)), x⟫ = _
    rw [inner_add_left,real_inner_smul_left,hpin]
    exact congrArg _ (show ⟪Q (C (Q x)), x⟫ = ⟪C (Q x),Q x⟫ from W.orthogonal.starProjection_isSymmetric _ _)
  have posP : P.IsPositive := (ContinuousLinearMap.isPositive_iff _).mpr
    ⟨W.starProjection_isSymmetric, fun x => W.re_inner_starProjection_nonneg x⟩
  have hs : 0 ≤ s := hA.inner_nonneg_left u
  have posX : X.IsPositive := (posP.smul_of_nonneg hs).add (hC.conj_starProjection W.orthogonal)
  have Ap (x) : ⟪A x,x⟫ = τ*‖P x‖^2 + ⟪A (Q x),Q x⟫ := by
    have dec : P x + Q x = x := W.starProjection_add_starProjection_orthogonal x
    have herm : ⟪A (Q x),P x⟫ = ⟪Q x,A (P x)⟫ := hA.inner_left_eq_inner_right _ _
    have orth : ⟪P x,Q x⟫ = 0 :=
      (W.mem_orthogonal _).mp (W.orthogonal.starProjection_apply_mem x) _ (W.starProjection_apply_mem x)
    have apx := hew _ (W.starProjection_apply_mem x)
    change A (P x) = τ • P x at apx
    calc
      _ = ⟪A (P x + Q x), P x + Q x⟫ := congrArg₂ (inner ℝ) (congrArg A dec.symm) dec.symm
      _ = _ := by rw [map_add,inner_add_left,inner_add_right,inner_add_right,herm,apx,
        real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,orth,real_inner_comm (P x) (Q x),
        orth,real_inner_self_eq_norm_sq]; ring
  apply (rankOne_witness_iff hu).mpr
  refine ⟨X,posX,?_,s,?_,?_⟩
  · rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (posX.isSymmetric.sub hA.isSymmetric)]
    apply ciSup_le; intro x
    by_cases hx : x=0
    · simpa [hx] using (abs_nonneg _).trans hcost
    have hdiff : |⟪(C-A) (Q x),Q x⟫| ≤ δ*‖Q x‖^2 := calc
      _ ≤ ‖(C-A) (Q x)‖*‖Q x‖ := abs_real_inner_le_norm _ _
      _ ≤ (δ*‖Q x‖)*‖Q x‖ := mul_le_mul_of_nonneg_right
        (((C-A).le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
    change |⟪(X-A) x,x⟫ / ‖x‖^2| ≤ δ
    rw [abs_div,abs_of_nonneg (sq_nonneg ‖x‖),div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx)),
      sub_apply,inner_sub_left,xp,Ap,← qr x]
    rw [sub_apply,inner_sub_left] at hdiff
    apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp hdiff).1,(abs_le.mp hdiff).2,
      mul_le_mul_of_nonneg_right (abs_le.mp hcost).1 (sq_nonneg ‖P x‖),
      mul_le_mul_of_nonneg_right (abs_le.mp hcost).2 (sq_nonneg ‖P x‖)]
  · have pu : P u = 0 := W.starProjection_apply_eq_zero_iff.mpr huW
    have qu : Q u = u := W.orthogonal.starProjection_eq_self_iff.mpr huW
    change s • P u + Q (C (Q u)) = s • u
    rw [pu,qu,he,map_smul,qu,smul_zero,zero_add]
  · intro x
    let y := Q x
    let z := y-⟪u,y⟫ • u
    have hz : z ∈ Wᗮ := W.orthogonal.sub_mem (W.orthogonal.starProjection_apply_mem x) (W.orthogonal.smul_mem _ huW)
    have ho : ⟪u,z⟫ = 0 := by simp [z,inner_sub_right,real_inner_smul_right,hu]
    have hsq : ‖z‖^2 = ‖y‖^2-⟪u,y⟫^2 := by
      dsimp only [z]; rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hu,
        mul_one,sq_abs,real_inner_comm u y]; ring
    have h := hcap z hz ho
    rw [hsq] at h
    rw [xp,← qr x,hf]
    change s*‖P x‖^2+ (⟪u,y⟫^2*s + ⟪A z,z⟫) ≤ s*(‖P x‖^2+‖y‖^2)
    dsimp only [s] at *
    linarith

private theorem spectral_tail_gap {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}
    {g : ℝ} (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hg : ∀ i, a i = a 0 ∨ g ≤ a 0 - a i) (x : Space (n+1)) :
    let V := Module.End.eigenspace A.toLinearMap (a 0)
    ⟪A x,x⟫ ≤ a 0 * ‖x‖^2 - g * ‖V.orthogonal.starProjection x‖^2 := by
  let V := Module.End.eigenspace A.toLinearMap (a 0)
  let P := V.starProjection
  let Q := V.orthogonal.starProjection
  have ap : A (P x) = a 0 • P x := Module.End.mem_eigenspace_iff.mp (V.starProjection_apply_mem x)
  have top i (hi : a i = a 0) : v i ∈ V :=
    Module.End.mem_eigenspace_iff.mpr (by rw [← hi]; exact hf.2.2 i)
  have cl i (hi : a i ≠ a 0) : ⟪v i,P x⟫ = 0 := by
    have h := hA.inner_left_eq_inner_right (v i) (P x)
    rw [hf.2.2,ap,real_inner_smul_left,real_inner_smul_right] at h
    exact (mul_eq_zero.mp (show (a i - a 0)*⟪v i,P x⟫ = 0 by linarith)).resolve_left (sub_ne_zero.mpr hi)
  change ⟪A x,x⟫ ≤ a 0 * ‖x‖^2 - g*‖Q x‖^2
  rw [real_inner_comm x (A x),frame_rayleigh hf,← frame_parseval hf.1 x,
    ← frame_parseval hf.1 (Q x),Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro i _
  by_cases hi : a i = a 0
  · have hq : ⟪v i,Q x⟫=0 := (V.mem_orthogonal _).mp (V.orthogonal.starProjection_apply_mem x) _ (top i hi)
    simp [hi,hq]
  · have hq : ⟪v i,Q x⟫=⟪v i,x⟫ := by
      change ⟪v i,V.orthogonal.starProjection x⟫ = _
      rw [Submodule.starProjection_orthogonal_val,inner_sub_right,cl i hi,sub_zero]
    rw [hq]
    nlinarith [mul_nonneg (sub_nonneg.mpr ((hg i).resolve_left hi)) (sq_nonneg ⟪v i,x⟫)]

/-- For z perpendicular to u and to every top direction perpendicular to u,
its top component has squared relative length bounded by the tail mass of u. -/
private theorem crossed_projections (V : Submodule ℝ (Space (n+1))) (hu : ‖u‖ = 1)
    {z : Space (n+1)} (hz : z ∈ Vᗮ ⊔ (ℝ ∙ u)) (ho : ⟪u,z⟫=0) :
    ‖V.starProjection z‖^2 ≤ ‖V.orthogonal.starProjection u‖^2 * ‖z‖^2 := by
  obtain ⟨y,hy,w,hw,hzw⟩ := Submodule.mem_sup.mp hz
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  subst z
  have ht : ⟪u,y⟫ = -t := by
    simp [inner_add_right,real_inner_smul_right,hu] at ho
    linarith
  have htu : ⟪V.orthogonal.starProjection u,y⟫ = -t := by
    rw [Submodule.starProjection_orthogonal_val,inner_sub_left,ht,
      (V.mem_orthogonal _).mp hy _ (V.starProjection_apply_mem u),sub_zero]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (V.orthogonal.starProjection u) y) 2
  simp only [htu,abs_neg,sq_abs,mul_pow] at hs
  have hsum := V.norm_sq_eq_add_norm_sq_starProjection u
  rw [hu,one_pow] at hsum
  rw [map_add,map_smul,V.starProjection_apply_eq_zero_iff.mpr hy,zero_add,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm u y,ht,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
  nlinarith [congrArg (fun d : ℝ => t^2*d) hsum]

/-- Appendix K's exact unit-direction test, with arbitrary multiplicity of
the nominal top eigenvalue and any spectral gap strictly above 2δ. -/
theorem rankOne_direction_iff {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}
    {g : ℝ} (hA : A.IsPositive) (hf : OrderedFrame A v a) (hδ : 0 < δ)
    (hg : 2*δ < g) (hgap : ∀ i, a i = a 0 ∨ g ≤ a 0-a i) (hu : ‖u‖ = 1) :
    u ∈ covarianceClass A 0 δ 1 ↔
      a 0 - ⟪A u,u⟫ ≤ δ ∧ ‖rankOneResidual A u‖ ≤ δ := by
  constructor
  · intro hk
    exact ⟨(rankOne_loss_lt hA hf hδ hg hgap hu hk).le,rankOne_residual_le hu hk⟩
  · rintro ⟨hl,hr⟩
    let V := Module.End.eigenspace A.toLinearMap (a 0)
    let U := Submodule.span ℝ ({u}:Set (Space (n+1)))
    let W := (V.orthogonal ⊔ U).orthogonal
    have he : W = V ⊓ U.orthogonal := by
      rw [show W = (V.orthogonal ⊔ U).orthogonal from rfl,← Submodule.inf_orthogonal,
        Submodule.orthogonal_orthogonal]
    have huW : u ∈ Wᗮ := by
      change u ∈ (V.orthogonal ⊔ U).orthogonal.orthogonal
      rw [Submodule.orthogonal_orthogonal]
      exact (show U ≤ V.orthogonal ⊔ U from le_sup_right) (Submodule.mem_span_singleton_self u)
    have hl0 : 0 ≤ a 0 - ⟪A u,u⟫ := by
      have h := orderedFrame_rayleigh hA hf u
      simpa [sub_nonneg,hu] using h
    apply block_witness W hA hu huW (τ := a 0)
      (fun w hw => Module.End.mem_eigenspace_iff.mp (show w ∈ V from (he ▸ hw).1))
      (by simpa [abs_of_nonneg hl0] using hl) hr
    intro z hz ho
    have hsu : g*‖V.orthogonal.starProjection u‖^2 ≤ a 0-⟪A u,u⟫ := by
      have h := spectral_tail_gap hA hf hgap u
      change ⟪A u,u⟫ ≤ a 0*‖u‖^2 - g*‖V.orthogonal.starProjection u‖^2 at h
      rw [hu,one_pow,mul_one] at h
      linarith
    have hcross := crossed_projections V hu (z := z)
      (show z ∈ V.orthogonal ⊔ U by simpa [W] using hz) ho
    have htail := spectral_tail_gap hA hf hgap z
    change ⟪A z,z⟫ ≤ a 0*‖z‖^2 - g*‖V.orthogonal.starProjection z‖^2 at htail
    have hg0 : 0 ≤ g := by linarith
    have hc : g*‖V.starProjection z‖^2 ≤ (a 0-⟪A u,u⟫)*‖z‖^2 := calc
      _ ≤ g*(‖V.orthogonal.starProjection u‖^2*‖z‖^2) := mul_le_mul_of_nonneg_left hcross hg0
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsu (sq_nonneg _)
    have hd := V.norm_sq_eq_add_norm_sq_starProjection z
    have h := mul_le_mul_of_nonneg_right (show 2*(a 0-⟪A u,u⟫) ≤ g by linarith) (sq_nonneg ‖z‖)
    nlinarith [congrArg (fun d : ℝ => g*d) hd]

end Paper
