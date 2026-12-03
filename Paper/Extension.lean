import Paper.VectorRisk
import ScalarPrice.Linear
import ScalarPrice.Attainment
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.LinearAlgebra.Isomorphisms

/-! Scalar and vector recovery on spans of joint state/noise bodies,
Proposition 6.1, (rec:extension). -/
open Set Metric
noncomputable section
namespace Paper.VectorRisk
variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
/-- On a compact signal set, a vector-valued linear decoder attains the minimax
linear risk, including at zero noise and with redundant observations. -/
theorem linearRisk_attained {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] G} {ε : ℝ}
    (hK : IsCompact K) (_hne : K.Nonempty) (_hε : 0 ≤ ε) :
    ∃ L : F →L[ℝ] G, bounds K O T ε L (linearRisk K O T ε) := by
  classical
  let I : Set (E × F) := K ×ˢ closedBall (0:F) ε
  let : CompactSpace I := isCompact_iff_compactSpace.mp (hK.prod (isCompact_closedBall (0:F) ε))
  let g : C(I, G) := ⟨fun p => T p.val.1, T.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
  let obs : C(I, F) := ⟨fun p => O p.val.1 + p.val.2,
    (O.continuous.comp (continuous_fst.comp continuous_subtype_val)).add
      (continuous_snd.comp continuous_subtype_val)⟩
  let A : (F →L[ℝ] G) →ₗ[ℝ] C(I, G) :=
    { toFun := fun L => ⟨fun i => L (obs i), L.continuous.comp obs.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := LinearMap.range A
  let err := fun p : P => ‖(p.val : C(I, G)) - g‖
  have herr : Continuous err := (continuous_subtype_val.sub continuous_const).norm
  let B := closedBall (0:P) (2*‖g‖)
  have hzero : (0:P) ∈ B := by simp [B, norm_nonneg]
  obtain ⟨p, _, hp⟩ := (isCompact_closedBall (0:P) (2*‖g‖)).exists_isMinOn
    ⟨0,hzero⟩ herr.continuousOn
  have best (q : P) : err p ≤ err q := by
    by_cases hq : q ∈ B
    · exact isMinOn_iff.mp hp q hq
    · have hle := isMinOn_iff.mp hp 0 hzero
      have hz : err (0:P) = ‖g‖ := by simp [err]
      rw [hz] at hle
      have hq' : 2*‖g‖ < ‖q‖ := by simpa [B, mem_closedBall] using hq
      have ht := norm_sub_le (q.val - g) (-g)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
      exact hle.trans (by dsimp [err]; change 2*‖g‖ < ‖q.val‖ at hq'; linarith)
  obtain ⟨L,hL⟩ := p.2
  let R := {r | ∃ J : F →L[ℝ] G, bounds K O T ε J r}
  have hLp : bounds K O T ε L (err p) := by
    refine ⟨norm_nonneg _, ?_⟩
    intro x hx e he
    let i : I := ⟨(x,e), ⟨hx, by simpa [mem_closedBall] using he⟩⟩
    have h := (p.val - g).norm_coe_le_norm i
    calc
      ‖L (O x + e) - T x‖ = ‖p.val i - g i‖ := by rw [← hL]; rfl
      _ ≤ err p := h
  have hmin : err p ≤ sInf R := by
    have hneR : R.Nonempty := ⟨err p, L, hLp⟩
    apply le_csInf hneR
    rintro r ⟨J,hr,hJ⟩
    let q : P := ⟨A J, J, rfl⟩
    apply (best q).trans
    apply ((q.val - g).norm_le hr).mpr
    rintro ⟨⟨x,e⟩,hx,he⟩
    exact hJ x hx e (by simpa [mem_closedBall] using he)
  exact ⟨L, hLp.1.trans hmin, fun x hx e he => (hLp.2 x hx e he).trans hmin⟩

omit [FiniteDimensional ℝ G] in
/-- Original ambient linear quotient argument, including a possibly
non-surjective data map. -/
theorem factor_on_kernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] F) (B : V →ₗ[ℝ] G) (h : LinearMap.ker A ≤ LinearMap.ker B) :
    ∃ L : F →L[ℝ] G, ∀ x, L (A x) = B x := by
  let f := ((LinearMap.ker A).liftQ B h).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := f.exists_extend
  refine ⟨L.toContinuousLinearMap,fun x => ?_⟩
  have h' := DFunLike.congr_fun hL (A.rangeRestrict x)
  change L (A x) = (LinearMap.ker A).liftQ B h (A.quotKerEquivRange.symm (A.rangeRestrict x)) at h'
  rw [show A.quotKerEquivRange.symm (A.rangeRestrict x) = A.ker.mkQ x from A.quotKerEquivRange_symm_apply_image x _] at h'
  exact h'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Convexifying the signal class preserves every bound of a linear rule. -/
theorem linear_bounds_hull {K : Set E} (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (L : F →L[ℝ] G) (ε r : ℝ) :
    bounds K O T ε L r ↔ bounds (convexHull ℝ K) O T ε L r := by
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr,fun x hx e he => ?_⟩
    let A := L.comp O - T
    have hconv : Convex ℝ (A ⁻¹' closedBall (-L e) r) :=
      (convex_closedBall _ _).linear_preimage A.toLinearMap
    have hequiv (z : E) : z ∈ A ⁻¹' closedBall (-L e) r ↔ ‖L (O z + e) - T z‖ ≤ r := by
      change dist (L (O z)-T z) (-L e) ≤ r ↔ _
      rw [dist_eq_norm,sub_neg_eq_add,map_add]
      simp only [sub_eq_add_neg,add_right_comm]
    exact (hequiv _).mp (convexHull_min (fun z hz => (hequiv z).mpr (h z hz e he)) hconv hx)
  · exact fun ⟨hr,h⟩ => ⟨hr,fun _ hx => h _ (subset_convexHull _ _ hx)⟩

def jointBall (K : Set E) (ε : ℝ) : Set (E × F) :=
  convexHull ℝ K ×ˢ closedBall 0 ε

abbrev JointSpan (K : Set E) (ε : ℝ) := Submodule.span ℝ (jointBall (F := F) K ε)

def jointData (K : Set E) (ε : ℝ) (O : E →L[ℝ] F) :
    (JointSpan (F := F) K ε) →ₗ[ℝ] F :=
  ((O.toLinearMap.comp (LinearMap.fst ℝ E F)) + (LinearMap.snd ℝ E F)).comp (JointSpan K ε).subtype

def jointTarget (K : Set E) (ε : ℝ) (T : E →L[ℝ] G) :
    (JointSpan (F := F) K ε) →ₗ[ℝ] G :=
  (T.toLinearMap.comp (LinearMap.fst ℝ E F)).comp (JointSpan K ε).subtype

def IsKernelExtension (K : Set E) (ε : ℝ) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    (W : JointSpan (F := F) K ε →ₗ[ℝ] G) : Prop :=
  ∀ v, jointData K ε O v = 0 → W v = jointTarget K ε T v

/-- Operator norm for the paper's gauge with unit ball C × εB, evaluated
as a supremum on the specified unit ball in its span. -/
def extensionNorm (K : Set E) (ε : ℝ) (W : JointSpan (F := F) K ε →ₗ[ℝ] G) : ℝ :=
  sSup ((fun v : JointSpan (F := F) K ε => ‖W v‖) '' {v | v.val ∈ jointBall K ε})

omit [FiniteDimensional ℝ G] in
private theorem ext_norm_bdd {K : Set E} (hK : IsCompact K) {ε : ℝ}
    (W : JointSpan (F := F) K ε →ₗ[ℝ] G) :
    BddAbove ((fun v : JointSpan (F := F) K ε => ‖W v‖) '' {v | v.val ∈ jointBall K ε}) := by
  have hc : IsCompact (jointBall (F := F) K ε) :=
    (ScalarPrice.compact_convexHull hK).prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := hc.bddAbove_image continuous_norm.continuousOn
  let V := W.toContinuousLinearMap
  refine ⟨‖V‖*B,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (V.le_opNorm v).trans (mul_le_mul_of_nonneg_left (hB (mem_image_of_mem _ hv)) (norm_nonneg _))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem joint_nonempty {K : Set E} (hne : K.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    {v : JointSpan (F := F) K ε | v.val ∈ jointBall K ε}.Nonempty := by
  obtain ⟨x,hx⟩ := hne
  have h : (x,(0:F)) ∈ jointBall K ε := ⟨subset_convexHull _ _ hx,by simpa [mem_closedBall] using hε⟩
  exact ⟨⟨_,Submodule.subset_span h⟩,h⟩

/-- The minimum operator norm among extensions from the joint data kernel
equals the optimal linear recovery error (rec:extension). -/
theorem linearRisk_isLeast_extension {K : Set E} (hK : IsCompact K) (hn : K.Nonempty)
    (O : E →L[ℝ] F) (T : E →L[ℝ] G) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLeast {r | ∃ W : JointSpan (F := F) K ε →ₗ[ℝ] G, IsKernelExtension K ε O T W ∧
      extensionNorm K ε W = r} (linearRisk K O T ε) := by
  classical
  let D := jointData K ε O
  let U := jointTarget (F := F) K ε T
  have hn' := joint_nonempty (F := F) hn hε
  have hInf : BddBelow {r | ∃ L : F →L[ℝ] G, bounds K O T ε L r} :=
    ⟨0,fun _ ⟨_,h⟩ => h.1⟩
  have lower (W : JointSpan (F := F) K ε →ₗ[ℝ] G) (hw : IsKernelExtension K ε O T W) :
      linearRisk K O T ε ≤ extensionNorm K ε W := by
    have hk : LinearMap.ker D ≤ LinearMap.ker (U-W) := by
      intro x hx
      exact sub_eq_zero.mpr (hw _ hx).symm
    obtain ⟨L,hL⟩ := factor_on_kernel D (U-W) hk
    have hb (v : JointSpan (F := F) K ε) (hv : v.val ∈ jointBall K ε) :
        ‖W v‖ ≤ extensionNorm K ε W := le_csSup (ext_norm_bdd hK W) (mem_image_of_mem _ hv)
    obtain ⟨v,hv⟩ := hn'
    refine csInf_le hInf ⟨L,(norm_nonneg _).trans (hb _ hv),fun x hx e he => ?_⟩
    have hxe : (x,e) ∈ jointBall K ε :=
      ⟨subset_convexHull _ _ hx,by simpa [mem_closedBall] using he⟩
    let p : JointSpan (F := F) K ε := ⟨(x,e),Submodule.subset_span hxe⟩
    have hh : L (O x+e) = T x - W p := hL p
    simpa only [hh,sub_sub_cancel_left,norm_neg] using (show ‖-(W p)‖ ≤ extensionNorm K ε W by simpa using hb p hxe)
  obtain ⟨L,hL⟩ := linearRisk_attained (O := O) (T := T) hK hn hε
  let W := U - L.toLinearMap.comp D
  have hw : IsKernelExtension K ε O T W := by
    intro v hv
    change U v - L (D v) = U v
    rw [show D v = 0 from hv,map_zero,sub_zero]
  refine ⟨⟨W,hw,le_antisymm ?_ (lower W hw)⟩,?_⟩
  · apply csSup_le (hn'.image _)
    rintro _ ⟨v,⟨hx,he⟩,rfl⟩
    have hl := ((linear_bounds_hull O T L ε _).mp hL).2 _ hx _ (by simpa [mem_closedBall] using he)
    exact (norm_sub_rev _ _).trans_le hl
  · rintro _ ⟨W,hw,rfl⟩
    exact lower W hw
/-- Norm of the target restricted to the data kernel, computed on the unit ball. -/
def kernelNorm (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ) : ℝ :=
  sSup ((fun v : JointSpan (F := F) K ε => ‖jointTarget K ε T v‖) ''
    {v | v.val ∈ jointBall K ε ∧ jointData K ε O v = 0})

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem kernelNorm_eq_ambiguity (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ) :
    kernelNorm K O T ε = sSup ((fun x => ‖T x‖) '' {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε}) := by
  unfold kernelNorm
  congr 1
  ext z
  constructor
  · rintro ⟨v,⟨⟨hx,he⟩,hz⟩,rfl⟩
    have hdata : O v.val.1 + v.val.2 = 0 := hz
    have hball : ‖v.val.2‖ ≤ ε := by simpa [mem_closedBall] using he
    refine ⟨v.val.1,⟨hx,?_⟩,rfl⟩
    simpa [eq_neg_of_add_eq_zero_left hdata] using hball
  · rintro ⟨x,⟨hx,ho⟩,rfl⟩
    have hxe : (x,-O x) ∈ jointBall K ε := ⟨hx,by simpa [mem_closedBall] using ho⟩
    exact ⟨⟨_,Submodule.subset_span hxe⟩,⟨hxe,show O x+ -O x = 0 by simp⟩,rfl⟩

omit [FiniteDimensional ℝ E] in
theorem kernelNorm_le_linearRisk {K : Set E} (hK : IsCompact K) (hn : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (O : E →L[ℝ] F) (T : E →L[ℝ] G) {ε : ℝ} (hε : 0 ≤ ε) :
    kernelNorm K O T ε ≤ linearRisk K O T ε := by
  obtain ⟨L,hL⟩ := linearRisk_attained (O := O) (T := T) hK hn hε
  obtain ⟨x,hx⟩ := hn
  have hzero : (0 : E) ∈ convexHull ℝ K := by
    have h := (convex_convexHull ℝ K) (subset_convexHull ℝ K hx)
      (subset_convexHull ℝ K (hsym x hx)) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_neg,add_neg_cancel] using h
  rw [kernelNorm_eq_ambiguity]
  apply csSup_le (s := (fun x => ‖T x‖) '' {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε}) ⟨_,0,⟨hzero,by simpa using hε⟩,rfl⟩
  rintro _ ⟨v,⟨hv,ho⟩,rfl⟩
  simpa using ((linear_bounds_hull O T L ε _).mp hL).2 v hv (-O v) (by simpa only [norm_neg] using ho)

/-- The dimension-only upper bound following the sharp projection-constant
estimate in (rec:extension-bound). This proof constructs one scalar decoder per coordinate. -/
theorem linearRisk_le_sqrt_dimension {p : ℕ} {K : Set E} (hK : IsCompact K) (hn : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (O : E →L[ℝ] F)
    (T : E →L[ℝ] EuclideanSpace ℝ (Fin p)) {ε : ℝ} (hε : 0 ≤ ε) :
    linearRisk K O T ε ≤ Real.sqrt p * kernelNorm K O T ε := by
  classical
  let D := {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε}
  let b := kernelNorm K O T ε
  have hC := ScalarPrice.compact_convexHull hK
  have hD : IsCompact D := hC.inter_right (isClosed_le O.continuous.norm continuous_const)
  obtain ⟨x₀,hx₀⟩ := hn
  have hc0 : (0 : E) ∈ convexHull ℝ K := by
    have h := (convex_convexHull ℝ K) (subset_convexHull ℝ K hx₀)
      (subset_convexHull ℝ K (hsym x₀ hx₀)) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_neg,add_neg_cancel] using h
  have h0 : (0:E) ∈ D := ⟨hc0,by simpa using hε⟩
  have eval (x : E) (hx : x ∈ D) : ‖T x‖ ≤ b := by
    dsimp only [b]
    rw [kernelNorm_eq_ambiguity]
    exact le_csSup (hD.image T.continuous.norm).bddAbove (mem_image_of_mem _ hx)
  have hb : 0 ≤ b := (norm_nonneg _).trans (eval 0 h0)
  let C (i : Fin p) := (EuclideanSpace.proj (𝕜 := ℝ) i).comp T
  have bound (i : Fin p) : ScalarPrice.linearRisk K O (C i) ε ≤ b := by
    rw [ScalarPrice.linearRisk_eq_ambiguity hK ⟨x₀,hx₀⟩ hsym hε]
    refine csSup_le (s := (C i) '' D) ⟨_,mem_image_of_mem _ h0⟩ ?_
    rintro _ ⟨x,hx,rfl⟩
    exact (le_abs_self ((T x) i)).trans ((PiLp.norm_apply_le (T x) i).trans (eval x hx))
  choose L hL using fun i : Fin p => ScalarPrice.linearRisk_attained (O := O) (T := C i)
    hK ⟨x₀,hx₀⟩ hε
  let Lall := (EuclideanSpace.equiv (Fin p) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)
  have hh := mul_nonneg (Real.sqrt_nonneg (p:ℝ)) hb
  refine csInf_le (s := {r | ∃ B : F →L[ℝ] EuclideanSpace ℝ (Fin p), bounds K O T ε B r})
    ⟨0,fun _ ⟨_,h⟩ => h.1⟩ ⟨Lall,hh,?_⟩
  intro x hx e he
  let z := Lall (O x+e) - T x
  have hzi (i : Fin p) : |z i| ≤ b := ((hL i).2 x hx e he).trans (bound i)
  have hsums : ∑ i : Fin p, (z i)^2 ≤ ∑ _ : Fin p, b^2 := by
    exact Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (hzi i)).1 (abs_le.mp (hzi i)).2
  have hz : ‖z‖^2 ≤ (p:ℝ) * b^2 := by simpa [EuclideanSpace.real_norm_sq_eq] using hsums
  change ‖z‖ ≤ Real.sqrt p * b
  apply (sq_le_sq₀ (norm_nonneg _) hh).mp
  simpa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg p)] using hz
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- Postcomposition by a contractive scalar quantity cannot increase unrestricted risk. -/
theorem scalar_projection_le_risk [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace F] [BorelSpace F] {K : Set E} (hc : IsCompact K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ) (l : G →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1) :
    ScalarPrice.risk K O (l.comp T) ε ≤ risk K O T ε := by
  obtain ⟨a,L,hL⟩ := linearBounds_nonempty hc O T ε
  apply le_csInf (s := {r | ∃ f : F → G, Measurable f ∧ bounds K O T ε f r})
    ⟨a,L,L.continuous.measurable,hL⟩
  rintro b ⟨f,hf,hb⟩
  apply csInf_le (s := {r | ∃ f : F → ℝ, Measurable f ∧ ScalarPrice.Bounds K O (l.comp T) ε f r})
    ⟨0,fun _ ⟨_,_,h⟩ => h.1⟩
  refine ⟨l ∘ f,l.continuous.measurable.comp hf,hb.1,fun x hx e he => ?_⟩
  change |l (f (O x+e)) - l (T x)| ≤ b
  rw [← map_sub, ← Real.norm_eq_abs]
  calc ‖l (f (O x+e)-T x)‖ ≤ ‖l‖*‖f (O x+e)-T x‖ := l.le_opNorm _
    _ ≤ 1 * ‖f (O x+e)-T x‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ ≤ b := by simpa using hb.2 x hx e he

omit [FiniteDimensional ℝ G] in
/-- The scalar-to-vector comparison step in the proof of (rec:spherical-bound):
the exact norm of the kernel restriction is at most κ times unrestricted vector risk. -/
theorem kernelNorm_le_of_scalar_comparison [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace F] [BorelSpace F]
    {K : Set E} (hK : IsCompact K) (hn : K.Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] G) {ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (h : ∀ t : E →L[ℝ] ℝ, ScalarPrice.linearRisk K O t ε ≤ κ * ScalarPrice.risk K O t ε) :
    kernelNorm K O T ε ≤ κ * risk K O T ε := by
  obtain ⟨x₀,hx₀⟩ := hn
  have hc0 : (0:E) ∈ convexHull ℝ K := by
    have h := (convex_convexHull ℝ K) (subset_convexHull ℝ K hx₀)
      (subset_convexHull ℝ K (hsym x₀ hx₀)) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [smul_neg,add_neg_cancel] using h
  let D := {x | x ∈ convexHull ℝ K ∧ ‖O x‖ ≤ ε}
  have hD : IsCompact D := (ScalarPrice.compact_convexHull hK).inter_right
    (isClosed_le O.continuous.norm continuous_const)
  have h0 : (0:E) ∈ D := ⟨hc0,by simpa using hε⟩
  rw [kernelNorm_eq_ambiguity]
  apply csSup_le (s := (fun x => ‖T x‖) '' D) ⟨_,mem_image_of_mem _ h0⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (T x)
  have hle : l (T x) ≤ ScalarPrice.linearRisk K O (l.comp T) ε := by
    rw [ScalarPrice.linearRisk_eq_ambiguity hK ⟨x₀,hx₀⟩ hsym hε]
    exact le_csSup (hD.image (l.comp T).continuous).bddAbove (mem_image_of_mem _ hx)
  exact (he.symm.le.trans hle).trans ((h _).trans (mul_le_mul_of_nonneg_left
    (scalar_projection_le_risk hK O T ε l hl) hκ))
open scoped InnerProductSpace

/-- Support of a set in a specified vector direction. -/
def support (S : Set E) (v : E) : ℝ := sSup ((fun x => ⟪v,x⟫_ℝ) '' S)

theorem support_hull_max {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (v : E) :
    ∃ x ∈ K, support (convexHull ℝ K) v = ⟪v,x⟫_ℝ ∧ ∀ z ∈ K, ⟪v,z⟫_ℝ ≤ ⟪v,x⟫_ℝ := by
  let t := innerSL ℝ v
  obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn hne t.continuous.continuousOn
  have hle : K ⊆ t ⁻¹' Iic (t x) := fun z hz => isMaxOn_iff.mp hm _ hz
  have hcv := convexHull_min hle ((convex_Iic _).linear_preimage t.toLinearMap)
  refine ⟨x,hx, le_antisymm ?_ ?_,fun z hz => hle hz⟩
  · apply csSup_le ((hne.mono (subset_convexHull ℝ K)).image (fun z => ⟪v,z⟫_ℝ))
    rintro _ ⟨z,hz,rfl⟩
    exact hcv hz
  · exact le_csSup ((ScalarPrice.compact_convexHull hK).image t.continuous).bddAbove
      (mem_image_of_mem t (subset_convexHull ℝ K hx))

/-- A sharp error certificate for the particular scalar decoder y ↦ ⟪v,y⟫.
This includes ε=0 and v=0. -/
theorem scalar_bounds_iff_support {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (O : E →L[ℝ] F) (l : E) (v : F) {ε r : ℝ} (hε : 0 ≤ ε) :
    ScalarPrice.Bounds K O (innerSL ℝ l) ε (innerSL ℝ v) r ↔
      support (convexHull ℝ K) (l - O.adjoint v) + ε*‖v‖ ≤ r := by
  let w := l-O.adjoint v
  obtain ⟨x,hx,hmax,hle⟩ := support_hull_max hK hne w
  have heq (z:E) : ⟪w,z⟫_ℝ = ⟪l,z⟫_ℝ - ⟪v,O z⟫_ℝ := by
    rw [show w = l-O.adjoint v from rfl, inner_sub_left, O.adjoint_inner_left]
  have hab (z:E) (hz : z ∈ K) : |⟪w,z⟫_ℝ| ≤ ⟪w,x⟫_ℝ := by
    refine abs_le.mpr ⟨?_,hle z hz⟩
    have h := hle (-z) (hsym z hz)
    rw [inner_neg_right] at h
    linarith
  have hn : 0 ≤ ⟪w,x⟫_ℝ := (abs_nonneg _).trans (hab x hx)
  change _ ↔ support (convexHull ℝ K) w + ε*‖v‖ ≤ r
  rw [hmax]
  constructor
  · intro hb
    have witness : ∃ e : F, ‖e‖ ≤ ε ∧ ⟪v,e⟫_ℝ = -(ε*‖v‖) := by
      by_cases hv : v=0
      · subst v; exact ⟨0,by simpa using hε,by simp⟩
      let e := (-ε/‖v‖) • v
      have hvp := norm_pos_iff.mpr hv
      refine ⟨e,?_,?_⟩
      · simp only [e,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg hε,
          abs_of_pos hvp,div_mul_cancel₀ _ hvp.ne']
        rfl
      · rw [show e=(-ε/‖v‖) • v from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
        field_simp
    obtain ⟨e,he,ht⟩ := witness
    have h := (abs_le.mp (hb.2 x hx e he)).1
    simp only [innerSL_apply_apply,inner_add_right,ht] at h
    linarith [heq x]
  · intro hr
    refine ⟨by linarith [mul_nonneg hε (norm_nonneg v)],fun z hz e he => ?_⟩
    change |⟪v,O z+e⟫_ℝ-⟪l,z⟫_ℝ| ≤ r
    rw [inner_add_right,show ⟪v,O z⟫_ℝ + ⟪v,e⟫_ℝ - ⟪l,z⟫_ℝ =
      ⟪v,e⟫_ℝ - ⟪w,z⟫_ℝ by linarith [heq z]]
    have hnoise := (abs_real_inner_le_norm v e).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    exact (abs_sub _ _).trans ((add_le_add hnoise (hab z hz)).trans (by linarith))

/-- The exact, attained support-function minimum (rec:dual). -/
theorem scalarRisk_isLeast_support {K : Set E} (hK : IsCompact K) (hn : K.Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) (O : E →L[ℝ] F) (l : E) {ε : ℝ} (hε : 0 ≤ ε) :
    IsLeast (range (fun v : F => support (convexHull ℝ K) (l-O.adjoint v) + ε*‖v‖))
      (ScalarPrice.linearRisk K O (innerSL ℝ l) ε) := by
  have hbdd : BddBelow {r | ∃ L : F →L[ℝ] ℝ, ScalarPrice.Bounds K O (innerSL ℝ l) ε L r} :=
    ⟨0,fun _ ⟨_,h⟩ => h.1⟩
  have lower (v : F) : ScalarPrice.linearRisk K O (innerSL ℝ l) ε ≤
      support (convexHull ℝ K) (l-O.adjoint v) + ε*‖v‖ :=
    csInf_le hbdd ⟨innerSL ℝ v, (scalar_bounds_iff_support hK hn hsym O l v hε).mpr le_rfl⟩
  obtain ⟨L,hL⟩ := ScalarPrice.linearRisk_attained (O := O) (T := innerSL ℝ l) hK hn hε
  let v := (InnerProductSpace.toDual ℝ F).symm L
  have hV : innerSL ℝ v = L := by
    ext y
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨⟨v,le_antisymm ?_ (lower v)⟩,fun _ ⟨u,e⟩ => e ▸ lower u⟩
  exact (scalar_bounds_iff_support hK hn hsym O l v hε).mp (hV.symm ▸ hL)

end Paper.VectorRisk
