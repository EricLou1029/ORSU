import Paper.Extension
import Paper.SphericalConstant
import Paper.SphericalMoments
import Paper.GaussianAngular
import ScalarPrice.Borel
import ScalarPrice.Geometry
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Spherical averaging of scalar optimal rules in Proposition 6.1. -/
noncomputable section
namespace Paper.VectorRisk
open Set Metric MeasureTheory
open scoped RealInnerProductSpace

abbrev TargetSphere (p : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin p)) 1
variable {p : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem average_continuous_rules {K : Set E} (O : E →L[ℝ] F)
    (T : E →L[ℝ] EuclideanSpace ℝ (Fin p)) {b ε B δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ x ∈ K, ‖T x‖ ≤ B) (D : TargetSphere p → F →L[ℝ] ℝ)
    (hD : ∀ u x, x ∈ K → ∀ e : F, ‖e‖ ≤ ε →
      |D u (O x+e)-⟪u.val,T x⟫| ≤ b) :
    ∃ A : C(TargetSphere p, F →L[ℝ] ℝ), ∀ u x, x ∈ K → ∀ e : F, ‖e‖ ≤ ε →
      |A u (O x+e)-⟪u.val,T x⟫| ≤ b+δ*B := by
  classical
  let U (i : TargetSphere p) := ball i δ
  obtain ⟨I,hI⟩ := (isCompact_univ (X := TargetSphere p)).elim_finite_subcover U
    (fun _ => isOpen_ball) (fun u _ => mem_iUnion.mpr ⟨u,mem_ball_self hδ⟩)
  have hcov : (univ : Set (TargetSphere p)) ⊆ ⋃ i : I, U i.val := by
    intro u hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hI hu)
    obtain ⟨hi',hui⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi'⟩,hui⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : I => U i.val) (fun _ => isOpen_ball) hcov
  let A (u : TargetSphere p) := ∑ i : I, ρ i u • D i.val
  refine ⟨⟨A,continuous_finsetSum _ fun i _ => (ρ i).continuous.smul continuous_const⟩,?_⟩
  intro u x hx e he
  have hsum : ∑ i : I, ρ i u = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ u)
  change |(∑ i : I, ρ i u • D i.val) (O x+e) - ⟪u.val,T x⟫| ≤ _
  simp only [sum_apply,smul_apply,smul_eq_mul]
  calc
    _ = |∑ i : I, ρ i u * (D i.val (O x+e)-⟪u.val,T x⟫)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ i : I, |ρ i u * (D i.val (O x+e)-⟪u.val,T x⟫)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : I, ρ i u*(b+δ*B) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hz : ρ i u = 0
      · simp [hz]
      have hd : dist u i.val < δ := hρ i (subset_tsupport _ (show u ∈ Function.support (ρ i) from hz))
      have hd' : ‖i.val.val-u.val‖ ≤ δ := by
        rw [← dist_eq_norm,dist_comm]
        exact hd.le
      have ht := (abs_real_inner_le_norm (i.val.val-u.val) (T x)).trans
        (mul_le_mul hd' (hB x hx) (norm_nonneg _) hδ.le)
      rw [inner_sub_left] at ht
      rw [abs_mul,abs_of_nonneg (ρ.nonneg _ _)]
      apply mul_le_mul_of_nonneg_left _ (ρ.nonneg _ _)
      exact (abs_sub_le _ ⟪i.val.val,T x⟫ _).trans (add_le_add (hD _ x hx e he) ht)
    _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]

/-- The two moments of a spherical probability measure needed for optimal recovery. -/
structure SphericalMoments (p : ℕ) (μ : Measure (TargetSphere p)) (c : ℝ) : Prop where
  covariance (x y : EuclideanSpace ℝ (Fin p)) :
    (p:ℝ)*(∫ u : TargetSphere p, ⟪u.val,x⟫*⟪u.val,y⟫ ∂μ) = ⟪x,y⟫
  absolute (x : EuclideanSpace ℝ (Fin p)) :
    (p:ℝ)*(∫ u : TargetSphere p, |⟪u.val,x⟫| ∂μ) = c*‖x‖

private theorem intg {V : Type*} [NormedAddCommGroup V] {μ : Measure (TargetSphere p)}
    [IsFiniteMeasure μ] {f : TargetSphere p → V} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem spherical_decoder (μ : Measure (TargetSphere p)) [IsFiniteMeasure μ]
    {c : ℝ} (hμ : SphericalMoments p μ c) (hc : 0 ≤ c)
    {K : Set E} (O : E →L[ℝ] F) (T : E →L[ℝ] EuclideanSpace ℝ (Fin p))
    (A : C(TargetSphere p, F →L[ℝ] ℝ)) {ε r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ u x, x ∈ K → ∀ e : F, ‖e‖ ≤ ε → |A u (O x+e)-⟪u.val,T x⟫| ≤ r) :
    ∃ L : F →L[ℝ] EuclideanSpace ℝ (Fin p), bounds K O T ε L (c*r) := by
  let S (u : TargetSphere p) :=
    ContinuousLinearMap.smulRightL ℝ F (EuclideanSpace ℝ (Fin p)) (A u) u.val
  have hS : Continuous S :=
    ((ContinuousLinearMap.smulRightL ℝ F _).continuous.comp A.continuous).clm_apply
      continuous_subtype_val
  let L := (p:ℝ) • ∫ u, S u ∂μ
  refine ⟨L,mul_nonneg hc hr,?_⟩
  intro x hx e he
  let z := L (O x+e) - T x
  have hinner (v : EuclideanSpace ℝ (Fin p)) : ⟪v,z⟫ ≤ c*‖v‖*r := by
    let y := O x+e
    have hi := (innerSL ℝ v).integral_comp_comm
      (intg (μ := μ) (hS.clm_apply (continuous_const (y := y))))
    have hL : ⟪v,L y⟫ = (p:ℝ) * ∫ u : TargetSphere p, (A u y)*⟪u.val,v⟫ ∂μ := by
      change ⟪v,(p:ℝ) • (∫ u, S u ∂μ) y⟫ = _
      rw [real_inner_smul_right,ContinuousLinearMap.integral_apply (intg (μ := μ) hS)]
      apply congrArg ((p:ℝ)*·)
      change (innerSL ℝ v) (∫ u, S u y ∂μ) = _
      rw [← hi]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by
        change ⟪v,(A u y) • u.val⟫ = _
        rw [real_inner_smul_right,real_inner_comm u.val v]
    have HA : Continuous (fun u : TargetSphere p => (A u y)*⟪u.val,v⟫) :=
      (A.continuous.clm_apply continuous_const).mul (continuous_subtype_val.inner continuous_const)
    have HT : Continuous (fun u : TargetSphere p => ⟪u.val,T x⟫*⟪u.val,v⟫) :=
      (continuous_subtype_val.inner continuous_const).mul (continuous_subtype_val.inner continuous_const)
    have hmaj : Continuous (fun u : TargetSphere p => |⟪u.val,v⟫| * r) :=
      (continuous_subtype_val.inner continuous_const).abs.mul continuous_const
    have hcomp := integral_mono (intg (μ := μ) (HA.sub HT)) (intg (μ := μ) hmaj) (fun u => by
      change (A u y)*⟪u.val,v⟫-⟪u.val,T x⟫*⟪u.val,v⟫ ≤ _
      rw [← sub_mul]
      exact (le_abs_self _).trans (by
        rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (hA u x hx e he) (abs_nonneg _)))
    change ⟪v,L y - T x⟫ ≤ _
    rw [inner_sub_right,hL,real_inner_comm (T x) v,← hμ.covariance (T x) v,← mul_sub,
      ← integral_sub (intg (μ := μ) HA) (intg (μ := μ) HT)]
    calc
      _ ≤ (p:ℝ)*(∫ u : TargetSphere p, |⟪u.val,v⟫| * r ∂μ) :=
        mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)
      _ = _ := by rw [integral_mul_const,← mul_assoc,hμ.absolute]
  have h := hinner z
  rw [real_inner_self_eq_norm_sq] at h
  change ‖z‖ ≤ c*r
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · rw [← hz]; exact mul_nonneg hc hr
  · nlinarith [h]

/-- The sharp projection estimate from spherical covariance and first absolute moment.
Near-optimal scalar rules are patched continuously, so no measurable choice of
norm-preserving Hahn–Banach extensions is needed. -/
theorem linearRisk_le_of_spherical_moments (μ : Measure (TargetSphere p)) [IsFiniteMeasure μ]
    {c : ℝ} (hμ : SphericalMoments p μ c) (hc : 0 ≤ c)
    {K : Set E} (hK : IsCompact K) (hn : K.Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] EuclideanSpace ℝ (Fin p)) {ε : ℝ} (hε : 0 ≤ ε) :
    linearRisk K O T ε ≤ c * kernelNorm K O T ε := by
  classical
  let V := {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε}
  let b := kernelNorm K O T ε
  have hV : IsCompact V := (ScalarPrice.compact_convexHull hK).inter_right
    (isClosed_le O.continuous.norm continuous_const)
  obtain ⟨x₀,hx₀⟩ := hn
  have h0 : (0 : E) ∈ V := by
    refine ⟨?_,by simpa using hε⟩
    have h := (convex_convexHull ℝ K) (subset_convexHull ℝ K hx₀)
      (subset_convexHull ℝ K (hsym x₀ hx₀)) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_neg,add_neg_cancel] using h
  have eval (x : E) (hx : x ∈ V) : ‖T x‖ ≤ b := by
    dsimp only [b]; rw [kernelNorm_eq_ambiguity]
    exact le_csSup (hV.image T.continuous.norm).bddAbove (mem_image_of_mem _ hx)
  have hb : 0 ≤ b := (norm_nonneg _).trans (eval 0 h0)
  let C (u : TargetSphere p) := (innerSL ℝ u.val).comp T
  have bound (u : TargetSphere p) : ScalarPrice.linearRisk K O (C u) ε ≤ b := by
    rw [ScalarPrice.linearRisk_eq_ambiguity hK ⟨x₀,hx₀⟩ hsym hε]
    refine csSup_le (s := (C u) '' V) ⟨_,mem_image_of_mem _ h0⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    change ⟪u.val,T x⟫ ≤ b
    have hu : ‖u.val‖ = 1 := by simp
    simpa [hu] using (real_inner_le_norm u.val (T x)).trans
      (mul_le_mul_of_nonneg_left (eval x hx) (norm_nonneg _))
  choose D hD using fun u : TargetSphere p =>
    ScalarPrice.linearRisk_attained (O := O) (T := C u) hK ⟨x₀,hx₀⟩ hε
  obtain ⟨B,hB⟩ := hK.bddAbove_image T.continuous.norm.continuousOn
  have hB' (x : E) (hx : x ∈ K) : ‖T x‖ ≤ B := hB (mem_image_of_mem _ hx)
  have hBn := (norm_nonneg _).trans (hB' x₀ hx₀)
  apply le_of_forall_pos_le_add
  intro η hη
  let δ := η / (c*B+1)
  have hden : 0 < c*B+1 := by positivity
  have hδ : 0 < δ := div_pos hη hden
  obtain ⟨A,hA⟩ := average_continuous_rules O T hδ hB' D
    (fun u x hx e he => ((hD u).2 x hx e he).trans (bound u))
  obtain ⟨L,hL⟩ := spherical_decoder μ hμ hc O T A
    (add_nonneg hb (mul_nonneg hδ.le hBn)) hA
  have hr : linearRisk K O T ε ≤ c*(b+δ*B) := csInf_le
    (s := {r | ∃ J : F →L[ℝ] EuclideanSpace ℝ (Fin p), bounds K O T ε J r})
    ⟨0,fun _ ⟨_,h⟩ => h.1⟩ ⟨L,hL⟩
  have heq : δ*(c*B+1) = η := div_mul_cancel₀ _ hden.ne'
  change linearRisk K O T ε ≤ c*b+η
  nlinarith only [hr,hδ.le,heq]

/-- The upper inequality in (rec:extension-bound), with the exact gamma-function
constant for every positive target dimension. -/
theorem linearRisk_le_sphericalConstant {K : Set E} (hp : 0 < p)
    (hK : IsCompact K) (hn : K.Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] EuclideanSpace ℝ (Fin p)) {ε : ℝ} (hε : 0 ≤ ε) :
    linearRisk K O T ε ≤ sphericalConstant p * kernelNorm K O T ε := by
  obtain ⟨μ,hprob,hcov,habs⟩ := sphere_probability_of_gaussian hp
    gaussian_abs_inner_integral gaussian_inner_mul_inner_integral
  let _ := hprob
  exact linearRisk_le_of_spherical_moments μ ⟨hcov,habs⟩ (sphericalConstant_pos hp).le
    hK hn hsym O T hε

/-- Scalar comparison on a fixed experiment implies (rec:spherical-bound). -/
theorem linearRisk_le_spherical_of_scalar_comparison [MeasurableSpace F] [BorelSpace F]
    {K : Set E} (hp : 0 < p) (hK : IsCompact K) (hn : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (O : E →L[ℝ] F) (T : E →L[ℝ] EuclideanSpace ℝ (Fin p))
    {ε κ : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t : E →L[ℝ] ℝ, ScalarPrice.linearRisk K O t ε ≤ κ * ScalarPrice.risk K O t ε) :
    linearRisk K O T ε ≤ κ * sphericalConstant p * risk K O T ε := by
  have hc := (sphericalConstant_pos hp).le
  have upper := linearRisk_le_sphericalConstant hp hK hn hsym O T hε
  by_cases hκ : 0 ≤ κ
  · calc
      _ ≤ sphericalConstant p * kernelNorm K O T ε := upper
      _ ≤ sphericalConstant p * (κ * risk K O T ε) :=
        mul_le_mul_of_nonneg_left (kernelNorm_le_of_scalar_comparison hK hn hsym O T hε hκ h) hc
      _ = _ := by ring
  · have zero (t : E →L[ℝ] ℝ) : ScalarPrice.linearRisk K O t ε ≤ 0 * ScalarPrice.risk K O t ε := by
      have nonneg : 0 ≤ ScalarPrice.risk K O t ε := Real.sInf_nonneg (fun _ ⟨_,_,h'⟩ => h'.1)
      rw [zero_mul]
      exact (h t).trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hκ) nonneg)
    have hk := kernelNorm_le_of_scalar_comparison hK hn hsym O T hε le_rfl zero
    rw [zero_mul] at hk
    have hlin := upper.trans (mul_nonpos_of_nonneg_of_nonpos hc hk)
    have hr := (risk_le_linearRisk hK O T ε).trans hlin
    exact hlin.trans (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hκ) hc) hr)

omit [FiniteDimensional ℝ F] in
/-- Attainment of the constrained maximum in (rec:extension). -/
theorem kernelNorm_isGreatest {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {K : Set E} (hc : IsCompact K) (hn : K.Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] G) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest ((fun x => ‖T x‖) '' {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε})
      (kernelNorm K O T ε) := by
  let D := {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε}
  have hD : IsCompact D := (ScalarPrice.compact_convexHull hc).inter_right
    (isClosed_le O.continuous.norm continuous_const)
  have hz := ScalarPrice.halfDiff_subset_hull hsym (ScalarPrice.halfDiff_zero hn)
  have h0 : (0:E) ∈ D := ⟨hz,by simpa using hε⟩
  rw [kernelNorm_eq_ambiguity]
  exact ⟨(hD.image T.continuous.norm).sSup_mem ((show D.Nonempty from ⟨0,h0⟩).image _),
    fun _ h => le_csSup (hD.image T.continuous.norm).bddAbove h⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem signed_ambiguity_isGreatest {S : Set E} (hc : IsCompact S) (hz : 0 ∈ S)
    (hsym : ∀ x ∈ S, -x ∈ S) (O : E →L[ℝ] F) (t : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest ((fun x => |t x|) '' {x | x ∈ S ∧ ‖O x‖ ≤ ε}) (ScalarPrice.ambiguity S O t ε) := by
  let D := {x | x ∈ S ∧ ‖O x‖ ≤ ε}
  have hd : IsCompact D := hc.inter_right (isClosed_le O.continuous.norm continuous_const)
  have h0 : (0:E) ∈ D := ⟨hz,by simpa using hε⟩
  have hm (x : E) (hx : x ∈ D) : t x ≤ ScalarPrice.ambiguity S O t ε :=
    le_csSup (hd.image t.continuous).bddAbove (mem_image_of_mem t hx)
  have ha : 0 ≤ ScalarPrice.ambiguity S O t ε := by simpa using hm 0 h0
  obtain ⟨x,hx,heq⟩ := (hd.image t.continuous).sSup_mem ((show D.Nonempty from ⟨0,h0⟩).image t)
  change t x = ScalarPrice.ambiguity S O t ε at heq
  refine ⟨⟨x,hx,by simp [heq,abs_of_nonneg ha]⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  apply abs_le.mpr
  have hneg := hm (-y) ⟨hsym _ hy.1,by simpa using hy.2⟩
  rw [map_neg] at hneg
  exact ⟨by linarith,hm y hy⟩

open scoped Pointwise in
/-- The scalar linear error is both the constrained absolute maximum and the
unrestricted recovery error on the convex hull, as in (rec:dual). -/
theorem scalarRisk_hull_max [MeasurableSpace F] [BorelSpace F] {K : Set E}
    (hc : IsCompact K) (hn : K.Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (O : E →L[ℝ] F) (t : E →L[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest ((fun x => |t x|) '' {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε})
      (ScalarPrice.linearRisk K O t ε) ∧
    ScalarPrice.linearRisk K O t ε = ScalarPrice.risk (convexHull ℝ K) O t ε := by
  have hneg : -K = K := by
    ext x
    exact ⟨fun h => by simpa using hsym (-x) h,hsym x⟩
  have hcneg : -(convexHull ℝ K) = convexHull ℝ K := by rw [← convexHull_neg,hneg]
  have hsym' (x : E) (hx : x ∈ convexHull ℝ K) : -x ∈ convexHull ℝ K := by
    change x ∈ -(convexHull ℝ K)
    rwa [hcneg]
  have hd : ScalarPrice.halfDiff (convexHull ℝ K) = convexHull ℝ K := by
    apply le_antisymm
    · simpa only [(convex_convexHull ℝ K).convexHull_eq] using ScalarPrice.halfDiff_subset_hull hsym'
    · intro x hx
      refine ⟨x,hx,-x,hsym' _ hx,?_⟩
      module
  have hC := ScalarPrice.compact_convexHull hc
  rw [ScalarPrice.linearRisk_eq_ambiguity hc hn hsym hε,
    ScalarPrice.risk_eq_ambiguity hC (hn.mono (subset_convexHull ℝ K)) hε,hd]
  exact ⟨signed_ambiguity_isGreatest hC (ScalarPrice.halfDiff_subset_hull hsym
    (ScalarPrice.halfDiff_zero hn)) hsym' O t hε,rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Equality and attainment in (rec:ambiguity) for a scalar target, allowing
unsymmetric, nonconvex signal classes. -/
theorem scalarRisk_ambiguity_max [MeasurableSpace F] [BorelSpace F] {K : Set E}
    (hc : IsCompact K) (hn : K.Nonempty) (O : E →L[ℝ] F) (t : E →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest ((fun x => |t x|) '' {x | x ∈ ScalarPrice.halfDiff K ∧ ‖O x‖ ≤ ε})
      (ScalarPrice.risk K O t ε) := by
  rw [ScalarPrice.risk_eq_ambiguity hc hn hε]
  apply signed_ambiguity_isGreatest (ScalarPrice.halfDiff_compact hc) (ScalarPrice.halfDiff_zero hn)
    _ O t hε
  rintro _ ⟨x,hx,y,hy,rfl⟩
  refine ⟨y,hy,x,hx,?_⟩
  rw [← smul_neg,neg_sub]

end Paper.VectorRisk
