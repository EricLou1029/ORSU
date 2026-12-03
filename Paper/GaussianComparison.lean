import Paper.MomentGaussian
import Paper.MomentZero
import Mathlib.Analysis.Convex.Gauge

/-! The Gaussian gauge assumption and the two sharp trace-count factors in Theorem 10.1. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Pointwise
variable {n s : ℕ} {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def marginalStd (μ : Measure (Space s)) : Space s :=
  WithLp.toLp 2 (fun i => Real.sqrt (∫ x, (x i)^2 ∂μ))

def gaussianGaugeBound (S : Set (Space s)) (C : ℝ) : Prop :=
  ∀ μ : Measure (Space s), IsGaussian μ → (∫ x, x ∂μ) = 0 →
    (∫ x, (gauge S x)^2 ∂μ) ≤ C^2 * (gauge S (marginalStd μ))^2

theorem prior_nhds {S : Set (Space s)} (hc : Convex ℝ S) (hsym : ∀ x ∈ S, -x ∈ S)
    (hne : (interior S).Nonempty) : S ∈ nhds 0 := by
  obtain ⟨x,hx⟩ := hne
  have inc : (fun x : Space s => -x) ⁻¹' S ⊆ S := fun x h => by simpa using hsym (-x) h
  have hneg : -x ∈ interior S := interior_mono inc
    (preimage_interior_subset_interior_preimage continuous_neg (show -(-x) ∈ interior S by simpa))
  apply mem_interior_iff_mem_nhds.mp
  simpa using hc.interior hx hneg (a := (2:ℝ)⁻¹) (b := (2:ℝ)⁻¹) (by positivity) (by positivity) (by norm_num)

theorem gaussian_gauge_integrable (J : Space n →L[ℝ] Space s) (μ : Measure (Space n)) [IsGaussian μ]
    {S : Set (Space s)} (hc : Convex ℝ S) (h0 : S ∈ nhds 0) :
    Integrable (fun x => (gauge S (J x))^2) μ := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp h0
  have int := (gaussian_sq_integrable μ J).div_const (r^2)
  have cont : Continuous (fun x : Space n => (gauge S (J x))^2) :=
    ((continuous_gauge hc h0).comp J.continuous).pow 2
  apply int.mono' cont.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have ub : gauge S (J x) ≤ ‖J x‖/r := (le_div_iff₀ hr).mpr (by simpa [mul_comm] using
    (mul_gauge_le_norm (x := J x) hball))
  simpa only [div_pow] using (sq_le_sq₀ (gauge_nonneg _) (by positivity)).mpr ub

theorem feature_gauge_moment (J : Space n →L[ℝ] Space s) {S : Set (Space s)} (hc : Convex ℝ S)
    (h0 : S ∈ nhds 0) (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    {C : ℝ} (hg : gaussianGaugeBound S C) (V : Endom n) (hp : V.IsPositive)
    (hsq : squareMoment J V ∈ coordinateSquares S) :
    (∫ x, (gauge S (J x))^2 ∂(momentGaussian V hp)) ≤ C^2 := by
  let μ := momentGaussian V hp
  let ν := μ.map J
  have mean : (∫ x, x ∂ν) = 0 := by
    rw [show ν=μ.map J from rfl,ContinuousLinearMap.integral_id_map IsGaussian.integrable_id _,
      momentGaussian_mean,map_zero]
  have law : IsGaussian ν := inferInstanceAs (IsGaussian (μ.map J))
  have h := hg ν law mean
  have marginal : marginalStd ν = WithLp.toLp 2 (fun i => Real.sqrt (squareMoment J V i)) := by
    ext i
    change Real.sqrt (∫ x, (x i)^2 ∂(μ.map J))=_
    rw [integral_map J.continuous.aemeasurable (by fun_prop)]
    rw [momentGaussian_coordinate]
  have hmem := (coordinateSquares_sqrt solid _).mp hsq
  have hg1 := gauge_le_one_of_mem (marginal ▸ hmem.2 : marginalStd ν ∈ S)
  have hi : ∫ x, (gauge S x)^2 ∂ν = ∫ x, (gauge S (J x))^2 ∂μ :=
    integral_map J.continuous.aemeasurable ((continuous_gauge hc h0).pow 2).aestronglyMeasurable
  rw [hi] at h
  apply h.trans
  simpa using mul_le_mul_of_nonneg_left ((sq_le_sq₀ (gauge_nonneg _) zero_le_one).mpr hg1) (sq_nonneg C)

private theorem homogeneous_bound (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    {S : Set (Space s)} (hc : Convex ℝ S) (hs : IsClosed S) (h0 : S ∈ nhds 0)
    {M ε r : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (noiseless : ε=0 → O=0)
    (bound : ∀ x : Space n, ‖x‖ ≤ M → J x ∈ S → ‖O x‖ ≤ ε → ‖T x‖ ≤ r) (x : Space n) :
    ‖T x‖^2 ≤ r^2*(‖x‖^2/M^2+‖O x‖^2/ε^2+(gauge S (J x))^2) := by
  by_cases hx : x = 0
  · subst x; simp [gauge_zero]
  let a := ‖x‖/M
  let b := ‖O x‖/ε
  let c := gauge S (J x)
  let t := max a (max b c)
  have ha : 0 < a := div_pos (norm_pos_iff.mpr hx) hM
  have hb : 0 ≤ b := div_nonneg (norm_nonneg _) hε
  have hc' : 0 ≤ c := gauge_nonneg _
  have at' : a ≤ t := le_max_left _ _
  have bt : b ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ct : c ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have ht : 0 < t := ha.trans_le at'
  have nor (y : Space n) : ‖t⁻¹ • y‖ = ‖y‖/t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),div_eq_inv_mul]
  have hx' : ‖t⁻¹ • x‖ ≤ M := by
    rw [nor,div_le_iff₀ ht]; exact (by simpa [mul_comm] using (div_le_iff₀ hM).mp at')
  have jx' : J (t⁻¹ • x) ∈ S := by
    rw [map_smul,←hs.closure_eq,←gauge_le_one_iff_mem_closure hc h0,gauge_smul_of_nonneg (inv_pos.mpr ht).le]
    change t⁻¹*c ≤ 1
    rwa [←div_eq_inv_mul,div_le_one ht]
  have ox' : ‖O (t⁻¹ • x)‖ ≤ ε := by
    rcases hε.eq_or_lt with hz|he
    · rw [noiseless hz.symm]; simpa using hε
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),←div_eq_inv_mul,div_le_iff₀ ht]
    simpa [mul_comm] using (div_le_iff₀ he).mp bt
  have hh := bound _ hx' jx' ox'
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),←div_eq_inv_mul,div_le_iff₀ ht] at hh
  have tbound : t^2 ≤ a^2+b^2+c^2 := by
    rcases le_total a (max b c) with hl|hl
    · rw [show t=max b c from max_eq_right hl]
      rcases le_total b c with hu|hu
      · rw [max_eq_right hu]; nlinarith only [sq_nonneg a,sq_nonneg b]
      · rw [max_eq_left hu]; nlinarith only [sq_nonneg a,sq_nonneg c]
    · rw [show t=a from max_eq_left hl]; nlinarith only [sq_nonneg b,sq_nonneg c]
  have final := ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr ht.le)).mpr hh)
  rw [mul_pow] at final
  apply final.trans
  simpa [a,b,c,div_pow] using mul_le_mul_of_nonneg_left tbound (sq_nonneg r)

theorem gaussian_comparison (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    {S : Set (Space s)} (hS : IsCompact S) (hc : Convex ℝ S) (h0 : S ∈ nhds 0)
    (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    {C M ε r : ℝ} (hg : gaussianGaugeBound S C) (hM : 0 < M) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (noiseless : ε=0 → O=0)
    (bound : ∀ x : Space n, ‖x‖ ≤ M → J x ∈ S → ‖O x‖ ≤ ε → ‖T x‖ ≤ r)
    {V : Endom n} (hV : V ∈ primalSet J O (coordinateSquares S) M ε) :
    gramTrace T V ≤ r^2*(1+(if ε=0 then 0 else 1)+C^2) := by
  obtain ⟨hp,htr,ho,hf⟩ := hV
  let μ := momentGaussian V hp
  have i1 : Integrable (fun x : Space n => ‖x‖^2/M^2) μ :=
    ((IsGaussian.memLp_two_id (μ := μ)).norm.integrable_sq).div_const _
  have i2 := (gaussian_sq_integrable μ O).div_const (ε^2)
  have i3 := gaussian_gauge_integrable J μ hc h0
  have int := integral_mono (gaussian_sq_integrable μ T) (((i1.add i2).add i3).const_mul (r^2))
    (homogeneous_bound J O T hc hS.isClosed h0 hM hε hr noiseless bound)
  change (∫ x, ‖T x‖^2 ∂μ) ≤ ∫ x, r^2*(‖x‖^2/M^2+‖O x‖^2/ε^2+(gauge S (J x))^2) ∂μ at int
  have i12 : Integrable (fun x : Space n => ‖x‖^2/M^2+‖O x‖^2/ε^2) μ := i1.add i2
  rw [momentGaussian_energy,integral_const_mul,integral_add i12 i3,integral_add i1 i2,
    integral_div,integral_div,momentGaussian_trace,momentGaussian_energy] at int
  apply int.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add _ (feature_gauge_moment J hc h0 solid hg V hp hf)
  apply add_le_add ((div_le_one (sq_pos_of_pos hM)).mpr htr)
  split_ifs with h
  · simp [h]
  · exact (div_le_one (sq_pos_of_pos (lt_of_le_of_ne hε (Ne.symm h)))).mpr ho
end Paper.Moment
