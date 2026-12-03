import Paper.TwoQuadratic
import Paper.FiberRisk
import Paper.Extension
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Optimal recovery on ellipsoids (Lemma A.2). -/
noncomputable section
namespace Paper.Ellipsoid
open Set Metric
open scoped RealInnerProductSpace
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E]

private theorem exists_pinv (A : E →L[ℝ] F) :
    ∃ P : F →L[ℝ] E, (∀ y, A (P y) = A.toLinearMap.range.starProjection y) ∧
      (∀ y, P y ∈ A.toLinearMap.kerᗮ) := by
  let K := A.toLinearMap.ker
  let J := A.toLinearMap.range
  obtain ⟨r,hr⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    A.toLinearMap.range_rangeRestrict
  let lift := r.toContinuousLinearMap.comp J.orthogonalProjectionOnto
  let P := lift - K.starProjection.comp lift
  refine ⟨P,?_,fun y => K.sub_starProjection_mem_orthogonal (lift y)⟩
  intro y
  change A (lift y-K.starProjection (lift y)) = _
  rw [map_sub,show A (K.starProjection (lift y)) = 0 from K.starProjection_apply_mem _,sub_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun hr (J.orthogonalProjectionOnto y))

/-- The Moore–Penrose inverse sends a datum to the unique preimage of its
orthogonal projection onto the range lying in the orthogonal kernel complement. -/
def pinv (A : E →L[ℝ] F) : F →L[ℝ] E := (exists_pinv A).choose

theorem apply_pinv (A : E →L[ℝ] F) (y : F) :
    A (pinv A y) = A.toLinearMap.range.starProjection y := (exists_pinv A).choose_spec.1 y

theorem pinv_mem (A : E →L[ℝ] F) (y : F) : pinv A y ∈ A.toLinearMap.kerᗮ :=
  (exists_pinv A).choose_spec.2 y

theorem residual_eq_kernel_projection (A : E →L[ℝ] F) (x : E) :
    x-pinv A (A x) = A.toLinearMap.ker.starProjection x := by
  let K := A.toLinearMap.ker
  apply Eq.symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change A (x-pinv A (A x)) = 0
    rw [map_sub,apply_pinv,Submodule.starProjection_eq_self_iff.mpr (show A x ∈ A.toLinearMap.range from ⟨x,rfl⟩),sub_self]
  · intro w hw
    rw [sub_sub_cancel]
    exact (Submodule.mem_orthogonal' _ _).mp (pinv_mem A _) _ hw

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

def normalOperator (H : E →L[ℝ] E) (O : E →L[ℝ] F) (μ : ℝ) : E →L[ℝ] E :=
  H + μ • O.adjoint.comp O

def quadraticDecoder (H : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (μ : ℝ) :
    F →L[ℝ] G := T.comp ((pinv (normalOperator H O μ)).comp (μ • O.adjoint))

private theorem normal_eq (H : E →L[ℝ] E) (O : E →L[ℝ] F) (μ : ℝ) (hH : H.IsPositive)
    (hμ : 0 ≤ μ) (y : F) :
    normalOperator H O μ (pinv (normalOperator H O μ) (μ • O.adjoint y)) = μ • O.adjoint y := by
  let A := normalOperator H O μ
  have hA : A.IsPositive := hH.add (O.isPositive_adjoint_comp_self.smul_of_nonneg hμ)
  rw [apply_pinv]
  apply Submodule.starProjection_eq_self_iff.mpr
  change μ • O.adjoint y ∈ A.toLinearMap.range
  rw [← A.toLinearMap.range.orthogonal_orthogonal, hA.isSymmetric.orthogonal_range]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro z hz
  change A z = 0 at hz
  rcases hμ.eq_or_lt with he|hp
  · simp [← he]
  have hz' := congrArg (fun t : E => ⟪t,z⟫) hz
  change ⟪H z + μ • O.adjoint (O z),z⟫ = ⟪0,z⟫ at hz'
  rw [inner_add_left,real_inner_smul_left,O.adjoint_inner_left,real_inner_self_eq_norm_sq,
    inner_zero_left] at hz'
  have hn := hH.re_inner_nonneg_left z
  change 0 ≤ ⟪H z,z⟫ at hn
  have ho : O z=0 := by
    by_contra hne
    nlinarith only [hz',hn,mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr hne))]
  rw [real_inner_smul_left,O.adjoint_inner_left,ho,inner_zero_right,mul_zero]

/-- The pseudoinverse decoder estimate (eq:quadratic-decoder), also for
singular regularizers and a vanishing observation weight. -/
theorem quadratic_decoder_bound (H : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    {μ : ℝ} (hμ : 0 ≤ μ) (hH : H.IsPositive)
    (hdom : (normalOperator H O μ - T.adjoint.comp T).IsPositive) (x : E) (e : F) :
    ‖T x-quadraticDecoder H O T μ (O x+e)‖^2 ≤ ⟪x,H x⟫ + μ*‖e‖^2 := by
  let A := normalOperator H O μ
  let y := O x+e
  let k := pinv A (μ • O.adjoint y)
  have hak : A k = μ • O.adjoint y := normal_eq H O μ hH hμ y
  have hA : A.IsPositive := hH.add (O.isPositive_adjoint_comp_self.smul_of_nonneg hμ)
  have henergy (w : E) : ⟪A w,w⟫ = ⟪H w,w⟫ + μ*‖O w‖^2 := by
    change ⟪H w+μ • O.adjoint (O w),w⟫ = _
    rw [inner_add_left,real_inner_smul_left,O.adjoint_inner_left,real_inner_self_eq_norm_sq]
  have hnorm (w : E) : ‖T w‖^2 ≤ ⟪A w,w⟫ := by
    have h := hdom.re_inner_nonneg_left w
    change 0 ≤ ⟪A w-T.adjoint (T w),w⟫ at h
    rwa [inner_sub_left,T.adjoint_inner_left,real_inner_self_eq_norm_sq,sub_nonneg] at h
  have hHk := hH.re_inner_nonneg_left k
  change 0 ≤ ⟪H k,k⟫ at hHk
  have hys : 0 ≤ μ*‖y-O k‖^2 := mul_nonneg hμ (sq_nonneg _)
  rw [norm_sub_sq_real] at hys
  have cross (z : E) : ⟪A k,z⟫ = μ*⟪y,O z⟫ := by rw [hak,real_inner_smul_left,O.adjoint_inner_left]
  have kenergy := (henergy k).symm.trans (cross k)
  change ‖T x-T k‖^2 ≤ _
  rw [← map_sub]
  apply (hnorm (x-k)).trans
  have hsym : ⟪A x,k⟫ = ⟪x,A k⟫ := hA.isSymmetric x k
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hsym,
    real_inner_comm (A k) x,cross x,cross k,henergy,real_inner_comm x (H x)]
  have hs : ‖y‖^2 = ‖O x‖^2 + 2*⟪O x,e⟫ + ‖e‖^2 := by rw [show y=O x+e by rfl,norm_add_sq_real]
  have he : ⟪y,O x⟫ = ‖O x‖^2+⟪O x,e⟫ := by
    rw [show y=O x+e by rfl,inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (O x) e]
  rw [hs] at hys
  rw [he]
  nlinarith only [hys,hHk,kenergy]

open Paper.VectorRisk

private theorem decoder_bounds (W : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hW : W.IsPositive) {a b R ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hdom : (a • W+b • O.adjoint.comp O-T.adjoint.comp T).IsPositive) :
    bounds {x : E | ⟪x,W x⟫ ≤ R^2} O T ε (quadraticDecoder (a • W) O T b)
      (Real.sqrt (a*R^2+b*ε^2)) := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  intro x hx e he
  rw [norm_sub_rev]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  have h := quadratic_decoder_bound (a • W) O T hb (hW.smul_of_nonneg ha) hdom x e
  change ‖T x-quadraticDecoder (a • W) O T b (O x+e)‖^2 ≤ ⟪x,a • W x⟫ + b*‖e‖^2 at h
  rw [real_inner_smul_right] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hε).mpr he) hb))

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]

/-- The attained ambiguity and both risks, including zero noise. -/
theorem risk_values (W : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hW : W.IsPositive) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) :
    ∃ x : E, ⟪x,W x⟫ ≤ R^2 ∧ ‖O x‖ ≤ ε ∧
      risk {z : E | ⟪z,W z⟫ ≤ R^2} O T ε = ‖T x‖ ∧
      linearRisk {z : E | ⟪z,W z⟫ ≤ R^2} O T ε = ‖T x‖ ∧
      ‖T x‖^2 = sInf (Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε) ∧
      (0 < ε → IsLeast (Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε) (‖T x‖^2)) := by
  let K := {x : E | ⟪x,W x⟫ ≤ R^2}
  have hK : IsCompact K := Quadratic.isCompact_sublevel W hpos _
  have hgram (x : E) : ⟪x,(O.adjoint.comp O) x⟫ = ‖O x‖^2 := by
    change ⟪x,O.adjoint (O x)⟫ = _
    rw [O.adjoint_inner_right,real_inner_self_eq_norm_sq]
  have sum_pos (x : E) (hx : x ≠ 0) : 0 < ⟪x,W x⟫+⟪x,(O.adjoint.comp O) x⟫ := by
    rw [hgram]
    exact add_pos_of_pos_of_nonneg (hpos x hx) (sq_nonneg _)
  obtain ⟨z,hz,ho,_,he,hm⟩ := Quadratic.two_quadratic_duality W (O.adjoint.comp O) T hW
    O.isPositive_adjoint_comp_self sum_pos R ε
  rw [hgram] at ho
  have ho' := (sq_le_sq₀ (norm_nonneg _) hε).mp ho
  have hzD : z ∈ ScalarPrice.halfDiff K := by
    refine ⟨z,hz,-z,?_,?_⟩
    · change ⟪-z,W (-z)⟫ ≤ R^2
      simpa using hz
    · module
  have low : ‖T z‖ ≤ risk K O T ε := ambiguity_le_vector_risk hK O T hzD ho'
  have hnon : 0 ≤ linearRisk K O T ε := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
  have upper (t : ℝ) (ht : t ∈ Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε) :
      linearRisk K O T ε ^ 2 ≤ t := by
    obtain ⟨a,b,ha,hb,hdom,rfl⟩ := ht
    have hdec := decoder_bounds W O T hW ha hb hε hdom (R := R)
    have hle : linearRisk K O T ε ≤ Real.sqrt (a*R^2+b*ε^2) := csInf_le
      (s := {r | ∃ L : F →L[ℝ] G, bounds K O T ε L r})
      ⟨0,fun _ ⟨_,h⟩ => h.1⟩ ⟨_,hdec⟩
    exact (Real.le_sqrt hnon (by positivity)).mp hle
  have hbdd : linearRisk K O T ε ^ 2 ≤ ‖T z‖^2 := by
    rw [he]
    by_cases hn : (Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε).Nonempty
    · exact le_csInf hn upper
    · obtain ⟨_,_,_,_,_,hm'⟩ := Quadratic.two_quadratic_duality W (O.adjoint.comp O) T hW
        O.isPositive_adjoint_comp_self sum_pos R (1:ℝ)
      obtain ⟨a,b,ha,hb,hd,_⟩ := (hm' hR (by norm_num)).1
      exact (hn ⟨_,a,b,ha,hb,hd,rfl⟩).elim
  have hup := (sq_le_sq₀ hnon (norm_nonneg _)).mp hbdd
  have hchain := risk_le_linearRisk hK O T ε
  exact ⟨z,hz,ho',le_antisymm (hchain.trans hup) low,le_antisymm hup (low.trans hchain),he,hm hR⟩

theorem risk_eq_max (W : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hW : W.IsPositive) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) :
    ∃ x : E, ⟪x,W x⟫ ≤ R^2 ∧ ‖O x‖ ≤ ε ∧
      risk {z : E | ⟪z,W z⟫ ≤ R^2} O T ε = ‖T x‖ := by
  obtain ⟨x,hx,ho,hr,_⟩ := risk_values W O T hW hpos hR hε
  exact ⟨x,hx,ho,hr⟩

theorem linear_optimal (W : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hW : W.IsPositive) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) :
    ∃ L : F →L[ℝ] G, bounds {z : E | ⟪z,W z⟫ ≤ R^2} O T ε L
      (risk {z : E | ⟪z,W z⟫ ≤ R^2} O T ε) := by
  obtain ⟨_,_,_,hr,hl,_⟩ := risk_values W O T hW hpos hR hε
  rw [hr,← hl]
  exact linearRisk_attained (Quadratic.isCompact_sublevel W hpos _) ⟨0,by simp [sq_nonneg]⟩ hε

/-- At positive noise an attained dual pair gives the minimax decoder in
the explicit Moore–Penrose form in Lemma A.2. -/
theorem positive_noise_decoder (W : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hW : W.IsPositive) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a • W+b • O.adjoint.comp O-T.adjoint.comp T).IsPositive ∧
      IsLeast (Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε) (a*R^2+b*ε^2) ∧
      bounds {z : E | ⟪z,W z⟫ ≤ R^2} O T ε (quadraticDecoder (a • W) O T b)
        (risk {z : E | ⟪z,W z⟫ ≤ R^2} O T ε) := by
  obtain ⟨x,_,_,hr,_,_,hmin⟩ := risk_values W O T hW hpos hR hε.le
  obtain ⟨a,b,ha,hb,hdom,hval⟩ := (hmin hε).1
  refine ⟨a,b,ha,hb,hdom,hval ▸ hmin hε,?_⟩
  have h := decoder_bounds W O T hW ha hb hε.le hdom (R := R)
  rwa [hval,Real.sqrt_sq (norm_nonneg _),← hr] at h

private theorem exists_positive_root (W : E →L[ℝ] E) (hW : W.IsPositive)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫) :
    ∃ S : E ≃L[ℝ] E, S.toContinuousLinearMap.IsPositive ∧ ∀ x, S (S x) = W x := by
  classical
  let b := hW.isSymmetric.eigenvectorBasis rfl
  let d := hW.isSymmetric.eigenvalues rfl
  let S := ∑ i, (Real.sqrt (d i)) • InnerProductSpace.rankOne ℝ (b i) (b i)
  have hS : S.IsPositive := ContinuousLinearMap.isPositive_sum _ fun i _ =>
    (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (Real.sqrt_nonneg _)
  have he (i) : S (b i) = Real.sqrt (d i) • b i := by
    simp [S,sum_apply,smul_apply,InnerProductSpace.rankOne_apply,orthonormal_iff_ite.mp b.orthonormal,
      ite_smul,smul_ite]
  have hs : S.comp S = W := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    change S (S (b i)) = W (b i)
    rw [he,map_smul,he,smul_smul,Real.mul_self_sqrt (hW.toLinearMap.nonneg_eigenvalues rfl i)]
    exact (hW.isSymmetric.apply_eigenvectorBasis rfl i).symm
  have hs' (x : E) : S (S x) = W x := DFunLike.congr_fun hs x
  have hi : Function.Injective S := (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    change S x=0 at hx
    by_contra hne
    have hw : W x=0 := by rw [← hs',hx,map_zero]
    simpa [hw] using hpos x hne)) : Function.Injective S.toLinearMap)
  let e := (LinearEquiv.ofInjectiveEndo S.toLinearMap hi).toContinuousLinearEquiv
  exact ⟨e,hS,hs'⟩

/-- The positive square root of a positive definite weight, as an invertible
operator. Its inverse is the whitening operator in (eq:ellipsoid-risk). -/
def positiveRoot (W : E →L[ℝ] E) (hW : W.IsPositive)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫) : E ≃L[ℝ] E :=
  (exists_positive_root W hW hpos).choose

theorem positiveRoot_spec (W : E →L[ℝ] E) (hW : W.IsPositive)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫) :
    (positiveRoot W hW hpos).toContinuousLinearMap.IsPositive ∧
      ∀ x, positiveRoot W hW hpos (positiveRoot W hW hpos x) = W x :=
  (exists_positive_root W hW hpos).choose_spec

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The zero-noise decoder and its exact minimax error, using the inverse
positive square root of the weight and the Moore–Penrose inverse of the
whitened observation. -/
theorem zero_noise_decoder (W : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hW : W.IsPositive) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫) {R : ℝ} (hR : 0 < R) :
    let J := (positiveRoot W hW hpos).symm.toContinuousLinearMap
    let B := O.comp J
    let N := ContinuousLinearMap.id ℝ E - (pinv B).comp B
    let L := (T.comp J).comp (pinv B)
    let K := {x : E | ⟪x,W x⟫ ≤ R^2}
    risk K O T 0 = R*‖(T.comp J).comp N‖ ∧ bounds K O T 0 L (risk K O T 0) := by
  let S := positiveRoot W hW hpos
  let J := S.symm.toContinuousLinearMap
  let B := O.comp J
  let N := ContinuousLinearMap.id ℝ E - (pinv B).comp B
  let L := (T.comp J).comp (pinv B)
  let C := (T.comp J).comp N
  let K := {x : E | ⟪x,W x⟫ ≤ R^2}
  change risk K O T 0 = R*‖C‖ ∧ bounds K O T 0 L (risk K O T 0)
  obtain ⟨hs,hcomp⟩ := positiveRoot_spec W hW hpos
  have he (x : E) : ⟪x,W x⟫ = ‖S x‖^2 := by
    have h : ⟪S x,S x⟫ = ⟪x,S (S x)⟫ := hs.isSymmetric x (S x)
    rw [real_inner_self_eq_norm_sq,show S (S x)=W x from hcomp x] at h
    exact h.symm
  have hN (u : E) : N u = B.toLinearMap.ker.starProjection u := residual_eq_kernel_projection B u
  have hres (x : E) : T x - L (O x) = C (S x) := by
    change T x-T (S.symm (pinv B (O x))) = T (S.symm (S x-pinv B (O (S.symm (S x)))))
    simp
  have hb : bounds K O T 0 L (R*‖C‖) := by
    refine ⟨mul_nonneg hR.le (norm_nonneg _),?_⟩
    intro x hx e he0
    have ez := norm_le_zero_iff.mp he0
    change ⟪x,W x⟫ ≤ R^2 at hx
    rw [he] at hx
    rw [ez,add_zero,norm_sub_rev,hres]
    calc
      ‖C (S x)‖ ≤ ‖C‖*‖S x‖ := C.le_opNorm _
      _ ≤ ‖C‖*R := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) hR.le).mp hx) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have upper : risk K O T 0 ≤ R*‖C‖ := csInf_le
    (s := {r | ∃ f : F → G, Measurable f ∧ bounds K O T 0 f r})
    ⟨0,fun _ ⟨_,_,h⟩ => h.1⟩ ⟨L,L.continuous.measurable,hb⟩
  have hr : 0 ≤ risk K O T 0 := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  have lower : ‖C‖ ≤ risk K O T 0 / R := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hr hR.le)
    intro u hu
    let x := S.symm (R • N u)
    have hn : ‖N u‖ ≤ 1 := (hN u) ▸ hu ▸ B.toLinearMap.ker.norm_starProjection_apply_le u
    have hx : x ∈ K := by
      change ⟪x,W x⟫ ≤ R^2
      rw [he,show S x = R • N u from S.apply_symm_apply _,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
      apply (sq_le_sq₀ (mul_nonneg hR.le (norm_nonneg _)) hR.le).mpr
      simpa using mul_le_mul_of_nonneg_left hn hR.le
    have hneg : -x ∈ K := by
      change ⟪-x,W (-x)⟫ ≤ R^2
      simpa [K] using hx
    have hd : x ∈ ScalarPrice.halfDiff K := ⟨x,hx,-x,hneg,by module⟩
    have hker : B (N u)=0 := by rw [hN]; exact B.toLinearMap.ker.starProjection_apply_mem u
    have hz : O x=0 := by
      change B (R • N u) = 0
      rw [map_smul,hker,smul_zero]
    have hlow := ambiguity_le_vector_risk (Quadratic.isCompact_sublevel W hpos (R^2))
      O T hd (show ‖O x‖ ≤ 0 by rw [hz,norm_zero])
    change ‖T (S.symm (R • N u))‖ ≤ risk K O T 0 at hlow
    rw [map_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hR] at hlow
    change R*‖C u‖ ≤ risk K O T 0 at hlow
    apply (le_div_iff₀ hR).mpr
    simpa only [mul_comm _ R] using hlow
  have eqr : risk K O T 0 = R*‖C‖ := le_antisymm upper
    (by simpa [mul_comm] using (le_div_iff₀ hR).mp lower)
  exact ⟨eqr,eqr.symm ▸ hb⟩

/-- Both equalities of (eq:ellipsoid-risk), with the maximum interpreted
as an attained greatest element rather than a bare supremum. -/
theorem ellipsoid_risk_squared (W : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hW : W.IsPositive) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) :
    let K := {x : E | ⟪x,W x⟫ ≤ R^2}
    IsGreatest ((fun x => ‖T x‖^2) '' {x | x ∈ K ∧ ‖O x‖ ≤ ε}) (risk K O T ε ^ 2) ∧
      risk K O T ε ^ 2 = sInf (Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε) := by
  let K := {x : E | ⟪x,W x⟫ ≤ R^2}
  have hK := Quadratic.isCompact_sublevel W hpos (R^2)
  obtain ⟨z,hz,ho,hr,_,he,_⟩ := risk_values W O T hW hpos hR hε
  change IsGreatest ((fun x => ‖T x‖^2) '' {x | x ∈ K ∧ ‖O x‖ ≤ ε}) (risk K O T ε ^ 2) ∧ _
  refine ⟨⟨⟨z,⟨hz,ho⟩,by rw [hr]⟩,?_⟩,by rw [hr,he]⟩
  rintro _ ⟨x,⟨hx,hox⟩,rfl⟩
  have hn : -x ∈ K := by simpa [K] using hx
  have hd : x ∈ ScalarPrice.halfDiff K := ⟨x,hx,-x,hn,by module⟩
  have low := ambiguity_le_vector_risk hK O T hd hox
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans low)).mpr low

/-- Every minimizing feasible pair gives the stated rule. This implication
also holds at zero noise whenever the dual admits a minimizer. -/
theorem optimal_rule_of_minimizing_pair (W : E →L[ℝ] E) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (hW : W.IsPositive) (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x,W x⟫)
    {R ε a b : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdom : (a • W+b • O.adjoint.comp O - T.adjoint.comp T).IsPositive)
    (hm : IsLeast (Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε) (a*R^2+b*ε^2)) :
    bounds {x : E | ⟪x,W x⟫ ≤ R^2} O T ε (quadraticDecoder (a • W) O T b)
      (risk {x : E | ⟪x,W x⟫ ≤ R^2} O T ε) := by
  let K := {x : E | ⟪x,W x⟫ ≤ R^2}
  have hr := (ellipsoid_risk_squared W O T hW hpos hR hε).2
  have hn : 0 ≤ risk K O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  have he : a*R^2+b*ε^2 = risk K O T ε^2 := hm.csInf_eq.symm.trans hr.symm
  have h := decoder_bounds W O T hW ha hb hε hdom (R := R)
  rwa [he,Real.sqrt_sq hn] at h

end Paper.Ellipsoid
