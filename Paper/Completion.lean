import Paper.GeometryCheck
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Exact capped completion for a positive operator with a spectral gap, Lemma D.1. -/
noncomputable section
namespace PaperGeometry
open Set
open scoped InnerProductSpace BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem cap_coefficient {β t z : ℝ} (ht : 0 < t) (hz : z = 0 ∨ t ≤ z)
    (hz0 : 0 ≤ z) (hzβ : z ≤ β) :
    (z-t)^2 / (β+t-z) + (z-t) ≤ β/(t*(β+t))*(z^2-t^2) := by
  have hd : 0 < β+t-z := by linarith
  have hbt : 0 < β+t := by linarith
  have hden : 0 < t*(β+t) := by have : 0 ≤ β := hz0.trans hzβ; positivity
  have hpoly : 0 ≤ β*z*(z-t)*(β-z) := by
    rcases hz with rfl | h
    · simp
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hz0.trans hzβ) hz0) (sub_nonneg.mpr h))
        (sub_nonneg.mpr hzβ)
  field_simp [hd, hden, hbt, ht]
  nlinarith only [hpoly]

private theorem cap_square_bound {ι : Type*} [Fintype ι] (v w z : ι → ℝ) {t β : ℝ}
    (ht : 0 < t) (h0 : ∀ i, 0 ≤ z i) (hβ : ∀ i, z i ≤ β)
    (hgap : ∀ i, z i = 0 ∨ t ≤ z i) (hv : ∑ i, (v i)^2 = 1)
    (hm : ∑ i, (z i)^2 * (v i)^2 = t^2) :
    (∑ i, (z i-t)*v i*w i)^2 ≤
      (t - ∑ i, z i*(v i)^2) * ∑ i, (β+t-z i)*(w i)^2 := by
  let c := β/(t*(β+t))
  have hd i : 0 < β+t-z i := by linarith [hβ i]
  let f i := (z i-t)^2/(β+t-z i)*(v i)^2
  let g i := (β+t-z i)*(w i)^2
  have hcs : (∑ i, (z i-t)*v i*w i)^2 ≤ (∑ i, f i) * ∑ i, g i := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro i _; exact mul_nonneg (div_nonneg (sq_nonneg _) (hd i).le) (sq_nonneg _)
    · intro i _; exact mul_nonneg (hd i).le (sq_nonneg _)
    · intro i _; apply le_of_eq; dsimp [f,g]; field_simp [(hd i).ne']
  have hsum : ∑ i, f i ≤ t - ∑ i, z i*(v i)^2 := by
    calc
      _ ≤ ∑ i, (c*((z i)^2-t^2) -(z i-t)) * (v i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (by
          linarith only [cap_coefficient ht (hgap i) (h0 i) (hβ i)]) (sq_nonneg _)
      _ = ∑ i, (c*((z i)^2*(v i)^2) - (c*t^2)*(v i)^2 - z i*(v i)^2 + t*(v i)^2) := by
        apply Finset.sum_congr rfl
        intro i _; ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv, hm]
        ring
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum
    (Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (sq_nonneg _)))

private theorem spectral_cap_forms (B : E →L[ℝ] E) (β : ℝ) (u : E)
    (hB : B.IsPositive) (hcap : (β • ContinuousLinearMap.id ℝ E-B).IsPositive)
    (hu : ‖u‖ = 1) (ht : 0 < ‖B u‖)
    (hgap : ∀ z : ℝ, Module.End.HasEigenvalue B.toLinearMap z → 0 < z → ‖B u‖ ≤ z) :
    (∀ x : E, ⟪B u-‖B u‖ • u,x⟫_ℝ^2 ≤
      (‖B u‖-⟪B u,u⟫_ℝ)*((β+‖B u‖)*‖x‖^2-⟪B x,x⟫_ℝ)) ∧
    (∀ x : E, ‖B u‖*‖B x‖^2 ≤ ⟪B (B x),B x⟫_ℝ) := by
  classical
  let n := Module.finrank ℝ E
  have hS := hB.toLinearMap.isSymmetric
  let b := hS.eigenvectorBasis (n := n) rfl
  let z := hS.eigenvalues (n := n) rfl
  let c (x : E) (i : Fin n) := ⟪b i,x⟫_ℝ
  have hev i : B (b i) = z i • b i := hS.apply_eigenvectorBasis rfl i
  have normb i : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have diag (x : E) i : c (B x) i = z i*c x i := by
    change ⟪b i,B x⟫_ℝ = _
    rw [← hB.inner_left_eq_inner_right, hev, real_inner_smul_left]
  have inn (x y : E) : (∑ i, c x i * c y i) = ⟪x,y⟫_ℝ := by
    rw [← b.sum_inner_mul_inner x y]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [c]
    rw [real_inner_comm x (b i)]
  have nrm (x : E) : ∑ i, (c x i)^2 = ‖x‖^2 := b.sum_sq_inner_right x
  have qform (x : E) : ∑ i, z i*(c x i)^2 = ⟪B x,x⟫_ℝ := by
    rw [← inn (B x) x]
    simp only [diag]
    apply Finset.sum_congr rfl; intro i _; ring
  have hz0 i : 0 ≤ z i := by
    have h := hB.inner_nonneg_left (b i)
    simpa [hev, real_inner_smul_left, real_inner_self_eq_norm_sq, normb] using h
  have hzβ i : z i ≤ β := by
    have h := hcap.inner_nonneg_left (b i)
    simpa [sub_apply, inner_sub_left, hev, real_inner_smul_left, real_inner_self_eq_norm_sq,
      normb, sub_nonneg] using h
  have hzg i : z i = 0 ∨ ‖B u‖ ≤ z i := by
    rcases (hz0 i).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hgap _ (hS.hasEigenvalue_eigenvalues rfl i) h)
  constructor
  · intro x
    have m2 : ∑ i, (z i)^2*(c u i)^2 = ‖B u‖^2 := by
      simpa [diag, mul_pow] using nrm (B u)
    have h := cap_square_bound (c u) (c x) z ht hz0 hzβ hzg (by simpa [hu] using nrm u) m2
    have lin : ∑ i, (z i-‖B u‖)*c u i*c x i = ⟪B u-‖B u‖ • u,x⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, ← inn (B u) x, ← inn u x, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; rw [diag]; ring
    have d : ∑ i, (β+‖B u‖-z i)*(c x i)^2 = (β+‖B u‖)*‖x‖^2 - ⟪B x,x⟫_ℝ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, nrm, qform]
    simpa only [lin,d,qform] using h
  · intro x
    rw [← nrm (B x), ← qform (B x), Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rcases hzg i with hz | h
    · simp [diag,hz]
    · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
/-- The rank-one correction before compression; its perturbation of `B` is
a scaled reflection, also when the residual `f` vanishes. -/
private theorem correction_bound (f : E) (t s : ℝ) (ht : 0 ≤ t)
    (hn : ‖f‖^2 = 2*t*s) (x : E) :
    ‖(s⁻¹ * ⟪f,x⟫_ℝ) • f - t • x‖ = t*‖x‖ := by
  by_cases hs : s = 0
  · simp [hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have he : ‖(s⁻¹ * ⟪f,x⟫_ℝ) • f - t • x‖^2 = (t*‖x‖)^2 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
      real_inner_smul_right,hn]
    field_simp [hs]
    ring
  exact (le_of_sq_le_sq he.le (mul_nonneg ht (norm_nonneg _))).antisymm
    (le_of_sq_le_sq he.ge (norm_nonneg _))

private theorem compress_correction (B J₀ : E →L[ℝ] E) (u : E) (β t : ℝ)
    (hB : B.IsSymmetric) (hJ : J₀.IsSymmetric) (hJu : J₀ u = 0)
    (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hpos : ∀ y, 0 ≤ ⟪J₀ (B y), B y⟫_ℝ)
    (hcap : ∀ x, ⟪J₀ x,x⟫_ℝ ≤ β*‖x‖^2)
    (hclose : ∀ x, ‖J₀ x-B x‖ ≤ t*‖x‖) :
    ∃ J : E →L[ℝ] E, J.IsPositive ∧ (β • ContinuousLinearMap.id ℝ E-J).IsPositive ∧
      J u = 0 ∧ ‖J-B‖ ≤ t := by
  let H := (Submodule.span ℝ ({u} : Set E)) ⊔ LinearMap.range B.toLinearMap
  let P := H.starProjection
  let J := P.comp (J₀.comp P)
  have hPB x : P (B x) = B x :=
    Submodule.starProjection_eq_self_iff.mpr
      (show B x ∈ H from (show LinearMap.range B.toLinearMap ≤ H from le_sup_right) ⟨x,rfl⟩)
  have hBP x : B (P x) = B x := by
    apply ext_inner_right ℝ
    intro y
    calc
      _ = ⟪P x,B y⟫_ℝ := hB _ _
      _ = ⟪x,P (B y)⟫_ℝ := H.starProjection_isSymmetric _ _
      _ = ⟪B x,y⟫_ℝ := by rw [hPB]; exact (hB x y).symm
  have hPu : P u = u := Submodule.starProjection_eq_self_iff.mpr
    ((show Submodule.span ℝ ({u} : Set E) ≤ H from le_sup_left) (Submodule.subset_span (by simp)))
  have hJs : J.IsSymmetric := by
    intro x y
    calc
      _ = ⟪J₀ (P x),P y⟫_ℝ := H.starProjection_isSymmetric _ _
      _ = ⟪P x,J₀ (P y)⟫_ℝ := hJ _ _
      _ = _ := H.starProjection_isSymmetric _ _
  have quad (x : E) : ⟪J x,x⟫_ℝ = ⟪J₀ (P x),P x⟫_ℝ := H.starProjection_isSymmetric _ _
  have hId : (β • ContinuousLinearMap.id ℝ E).IsSymmetric := by
    intro x y; simp [real_inner_smul_left, real_inner_smul_right]
  refine ⟨J,(ContinuousLinearMap.isPositive_iff _).2 ⟨hJs,?_⟩,
    (ContinuousLinearMap.isPositive_iff _).2 ⟨hId.sub hJs,?_⟩,by simp [J,hPu,hJu],?_⟩
  · intro x
    obtain ⟨a,ha,z,⟨y,hy⟩,he⟩ := Submodule.mem_sup.mp (H.starProjection_apply_mem x)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    change B y = z at hy
    subst z
    change c • u + B y = P x at he
    rw [quad, ← he, map_add, map_smul, hJu, smul_zero, zero_add, inner_add_right,
      real_inner_smul_right]
    have : ⟪J₀ (B y),u⟫_ℝ = 0 := (hJ (B y) u).trans (by change ⟪B y,J₀ u⟫_ℝ = 0; simp [hJu])
    simpa only [this, mul_zero, zero_add] using hpos y
  · intro x
    have hn := H.norm_starProjection_apply_le x
    have h := (hcap (P x)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hn 2) hβ)
    simpa [sub_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      quad,sub_nonneg] using h
  · apply ContinuousLinearMap.opNorm_le_bound _ ht
    intro x
    have h : (J-B) x = P (J₀ (P x)-B (P x)) := by simp [J,hBP,hPB]
    rw [h]
    exact (H.norm_starProjection_apply_le _).trans ((hclose _).trans
      (mul_le_mul_of_nonneg_left (H.norm_starProjection_apply_le x) ht))

/-- Exact capped completion (Lemma D.1). The gap assumption quantifies over every
positive eigenvalue and is vacuous for the zero operator. The minimum is attained. -/
theorem exact_capped_completion (B : E →L[ℝ] E) (β : ℝ) (u : E)
    (hB : B.IsPositive) (hcap : (β • ContinuousLinearMap.id ℝ E-B).IsPositive)
    (hu : ‖u‖ = 1)
    (hgap : ∀ z : ℝ, Module.End.HasEigenvalue B.toLinearMap z → 0 < z → ‖B u‖ ≤ z) :
    IsLeast {r : ℝ | ∃ J : E →L[ℝ] E, J.IsPositive ∧
      (β • ContinuousLinearMap.id ℝ E-J).IsPositive ∧ J u = 0 ∧ ‖J-B‖ = r} ‖B u‖ := by
  have lower (J : E →L[ℝ] E) (h : J u = 0) : ‖B u‖ ≤ ‖J-B‖ := by
    simpa [h,hu] using (J-B).le_opNorm u
  refine ⟨?_,?_⟩
  swap
  · rintro r ⟨J,_,_,h,he⟩
    exact (lower J h).trans_eq he
  by_cases hz : B u = 0
  · exact ⟨B,hB,hcap,hz,by simp [hz]⟩
  let t := ‖B u‖
  let a := ⟪B u,u⟫_ℝ
  let s := t-a
  let f := B u - t • u
  let Iₜ := t • ContinuousLinearMap.id ℝ E
  let R := s⁻¹ • InnerProductSpace.rankOne ℝ f f
  let J₀ := B-Iₜ+R
  have ht : 0 < t := norm_pos_iff.mpr hz
  have ha : a ≤ t := by simpa [a,t,hu] using real_inner_le_norm (B u) u
  have hs : 0 ≤ s := sub_nonneg.mpr ha
  have hfNorm : ‖f‖^2 = 2*t*s := by
    rw [show f = B u-t • u from rfl, norm_sub_sq_real, norm_smul,
      real_inner_smul_right, Real.norm_eq_abs, abs_of_pos ht, hu]
    dsimp [s,a,t]; ring
  have hfu : ⟪f,u⟫_ℝ = -s := by
    simp only [f,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
    dsimp [s,t,a]; ring
  have hApp (x : E) : J₀ x = B x - t • x + (s⁻¹ * ⟪f,x⟫_ℝ) • f := by simp [J₀,Iₜ,R,smul_smul]
  have hJu : J₀ u = 0 := by
    rw [hApp,hfu]; change f + (s⁻¹ * -s) • f = 0
    by_cases hs0 : s = 0
    · have hf : f = 0 := by
        apply norm_eq_zero.mp
        nlinarith [show ‖f‖^2 = 0 by simpa [hs0] using hfNorm]
      simp [hf]
    · simp [hs0]
  have hId : Iₜ.IsSymmetric := by intro x y; simp [Iₜ,real_inner_smul_left,real_inner_smul_right]
  have hR : R.IsSymmetric :=
    (InnerProductSpace.isPositive_rankOne_self (𝕜 := ℝ) f).isSymmetric.smul (by simp)
  have hJs : J₀.IsSymmetric := (hB.isSymmetric.sub hId).add hR
  have hforms := spectral_cap_forms B β u hB hcap hu ht hgap
  have quad (x : E) :
      ⟪J₀ x,x⟫_ℝ = ⟪B x,x⟫_ℝ - t*‖x‖^2 + s⁻¹*⟪f,x⟫_ℝ^2 := by
    rw [hApp,inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  have cap (x : E) : ⟪B x,x⟫_ℝ ≤ β*‖x‖^2 := by
    simpa [sub_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,sub_nonneg]
      using hcap.inner_nonneg_left x
  have hβ : 0 ≤ β := by simpa [hu] using (hB.inner_nonneg_left u).trans (cap u)
  have cap₀ x : ⟪J₀ x,x⟫_ℝ ≤ β*‖x‖^2 := by
    rw [quad]
    by_cases hs0 : s = 0
    · simp only [hs0,inv_zero,zero_mul,add_zero]
      exact (sub_le_self _ (mul_nonneg ht.le (sq_nonneg _))).trans (cap x)
    · have hh : ⟪f,x⟫_ℝ^2 ≤ s*((β+t)*‖x‖^2-⟪B x,x⟫_ℝ) := hforms.1 x
      have hdiv := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs)
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul] at hdiv
      linarith
  have pos₀ y : 0 ≤ ⟪J₀ (B y), B y⟫_ℝ := by
    rw [quad]
    exact add_nonneg (sub_nonneg.mpr (hforms.2 y)) (mul_nonneg (inv_nonneg.mpr hs) (sq_nonneg _))
  have close₀ x : ‖J₀ x-B x‖ ≤ t*‖x‖ := by
    rw [hApp,show B x - t • x + (s⁻¹ * ⟪f,x⟫_ℝ) • f - B x =
      (s⁻¹ * ⟪f,x⟫_ℝ) • f - t • x by abel]
    exact (correction_bound f t s ht.le hfNorm x).le
  obtain ⟨J,jpos,jcap,ju,jclose⟩ :=
    compress_correction B J₀ u β t hB.isSymmetric hJs hJu hβ ht.le pos₀ cap₀ close₀
  exact ⟨J,jpos,jcap,ju,jclose.antisymm (lower J ju)⟩

end PaperGeometry
