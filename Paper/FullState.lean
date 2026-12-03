import Paper.Model
import Paper.VectorRisk
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Proposition 3.3 of the manuscript. -/
noncomputable section
namespace Paper
open Set Metric
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private theorem small_step {K : Set E} (O : E →L[ℝ] F) {M ε : ℝ}
    (hc : IsCompact K) (hne : K.Nonempty) (hM : 0 < M) (hε : 0 ≤ ε)
    (hsize : ∀ x ∈ K, ‖x‖ ≤ M) (hgain : ∀ x ∈ K, ‖x‖ = M → ε < ‖O x‖) :
    ∃ L : F →L[ℝ] E, ∃ r < M, VectorRisk.bounds K O (ContinuousLinearMap.id ℝ E) ε L r := by
  let P := K ×ˢ closedBall (0:F) ε
  have hP : IsCompact P := hc.prod (isCompact_closedBall (0:F) ε)
  obtain ⟨x₀,h₀⟩ := hne
  have nP : P.Nonempty := ⟨(x₀,0), h₀, by simpa [mem_closedBall] using hε⟩
  let g := fun p : E × F => O.adjoint (O p.1 + p.2)
  let H := fun p : E × F => ⟪p.1, g p⟫
  let D := fun p : E × F => 1 + 2*|H p| + ‖g p‖ ^ 2
  let W := fun p : E × F => max (M^2 - ‖p.1‖^2) (2*H p) / D p
  have posD (p : E × F) : 0 < D p := by dsimp [D]; positivity
  have cW : Continuous W := by
    dsimp [W,H,D,g]
    fun_prop (disch := exact fun x => (posD x).ne')
  have posW (p : E × F) (hp : p ∈ P) : 0 < W p := by
    apply div_pos _ (posD p)
    rcases (hsize p.1 hp.1).lt_or_eq with h | h
    · apply lt_of_lt_of_le _ (le_max_left _ _)
      nlinarith [norm_nonneg p.1]
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      have hg := hgain p.1 hp.1 h
      have he : ‖p.2‖ ≤ ε := by simpa [mem_closedBall] using hp.2
      have hlow := (abs_le.mp (abs_real_inner_le_norm (O p.1) p.2)).1
      have hl : 0 < ‖O p.1‖ * (‖O p.1‖ - ‖p.2‖) :=
        mul_pos (hε.trans_lt hg) (sub_pos.mpr (he.trans_lt hg))
      dsimp [H,g]
      rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, real_inner_self_eq_norm_sq]
      nlinarith
  obtain ⟨p₀,hp₀,hmin⟩ := hP.exists_isMinOn nP cW.continuousOn
  let t := min 1 (W p₀ / 2)
  have ht : 0 < t := lt_min (by norm_num) (half_pos (posW p₀ hp₀))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htW (p) (hp : p ∈ P) : t < W p := calc
    t ≤ W p₀ / 2 := min_le_right _ _
    _ < W p₀ := half_lt_self (posW p₀ hp₀)
    _ ≤ W p := isMinOn_iff.mp hmin p hp
  let L : F →L[ℝ] E := t • O.adjoint
  let err := fun p : E × F => ‖p.1 - t • g p‖
  have cerr : Continuous err := by dsimp [err,g]; fun_prop
  have good (p) (hp : p ∈ P) : err p < M := by
    have bound := (lt_div_iff₀ (posD p)).mp (htW p hp)
    have hnorm : (err p)^2 = ‖p.1‖^2 - 2*t*H p + (t*‖g p‖)^2 := by
      simp only [err,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos ht,H]
      ring
    have hsq : (t*‖g p‖)^2 ≤ t * ‖g p‖^2 := by
      nlinarith [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht1)) (sq_nonneg ‖g p‖)]
    have hs := hsize p.1 hp.1
    rcases lt_max_iff.mp bound with hi | hi
    · dsimp [D] at hi
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (H p)) ht.le]
    · have hD : ‖g p‖^2 ≤ D p := by dsimp [D]; linarith [abs_nonneg (H p)]
      have htg := (mul_le_mul_of_nonneg_left hD ht.le).trans_lt hi
      nlinarith [mul_pos ht (sub_pos.mpr htg),sq_le_sq' (by linarith [norm_nonneg p.1]) hs]
  obtain ⟨p,hp,hmax⟩ := hP.exists_isMaxOn nP cerr.continuousOn
  refine ⟨L,err p,good p hp,norm_nonneg _,?_⟩
  intro x hx e he
  have h := isMaxOn_iff.mp hmax (x,e) ⟨hx,by simpa [mem_closedBall] using he⟩
  change ‖L (O x + e) - x‖ ≤ err p
  rw [norm_sub_rev]
  simpa [err,g,L] using h

/-- A compact symmetric subset of the amplitude ball admits strict full-state
gain precisely if every state on the boundary sphere is distinguishable from its negative. -/
theorem fullState_gain_iff_boundary {K : Set E} (O : E →L[ℝ] F) {M ε : ℝ}
    (hc : IsCompact K) (hn : K.Nonempty) (hM : 0 < M) (hε : 0 ≤ ε)
    (hsize : ∀ x ∈ K, ‖x‖ ≤ M) (hsym : ∀ x ∈ K, -x ∈ K) :
    (VectorRisk.risk K O (ContinuousLinearMap.id ℝ E) ε < M ↔
      VectorRisk.linearRisk K O (ContinuousLinearMap.id ℝ E) ε < M) ∧
    (VectorRisk.linearRisk K O (ContinuousLinearMap.id ℝ E) ε < M ↔
      ∀ x ∈ K, ‖x‖ = M → ε < ‖O x‖) := by
  let I := ContinuousLinearMap.id ℝ E
  have necessary (h : VectorRisk.risk K O I ε < M) (x) (hx : x ∈ K) (hnx : ‖x‖ = M) :
      ε < ‖O x‖ := by
    by_contra! he
    apply (not_le.mpr h)
    obtain ⟨r,L,hL⟩ := VectorRisk.linearBounds_nonempty hc O I ε
    apply le_csInf (show {v | ∃ f : F → E, Measurable f ∧ VectorRisk.bounds K O I ε f v}.Nonempty
      from ⟨r,L,L.continuous.measurable,hL⟩)
    rintro d ⟨f,_,h⟩
    have ha := h.2 x hx (-(O x)) (by simpa using he)
    have hb := h.2 (-x) (hsym x hx) (O x) he
    simp [I] at ha hb
    have ht := norm_sub_le (f 0 + x) (f 0 - x)
    have h2 : (f 0 + x) - (f 0 - x) = (2:ℝ) • x := by rw [two_smul]; abel
    rw [h2,norm_smul,hnx,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at ht
    linarith
  have suff (h : ∀ x ∈ K, ‖x‖ = M → ε < ‖O x‖) : VectorRisk.linearRisk K O I ε < M := by
    obtain ⟨L,r,hr,hL⟩ := small_step O hc hn hM hε hsize h
    exact (csInf_le (show BddBelow {v | ∃ f : F →L[ℝ] E, VectorRisk.bounds K O I ε f v}
      from ⟨0,fun _ ⟨_,hv⟩ => hv.1⟩) ⟨L,hL⟩).trans_lt hr
  have hle := VectorRisk.risk_le_linearRisk hc O I ε
  exact ⟨⟨fun h => suff (necessary h), fun h => hle.trans_lt h⟩,
    ⟨fun h => necessary (hle.trans_lt h),suff⟩⟩

def samplingGain (K : Set E) (O : E →L[ℝ] F) (M : ℝ) : ℝ :=
  sInf ((fun u => ‖O u‖) '' {u | ‖u‖ = 1 ∧ M • u ∈ K})

omit [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private theorem boundary_iff_samplingGain {K : Set E} (O : E →L[ℝ] F) {M ε : ℝ}
    (hc : IsCompact K) (hn : ∃ x ∈ K, ‖x‖ = M) (hm : 0 < M) :
    (∀ x ∈ K, ‖x‖ = M → ε < ‖O x‖) ↔ ε < M * samplingGain K O M := by
  let U := {u : E | ‖u‖ = 1 ∧ M • u ∈ K}
  let D := (fun u => ‖O u‖) '' U
  have hu : IsCompact U :=
    (isCompact_sphere (0:E) 1).of_isClosed_subset
      ((isClosed_eq continuous_norm continuous_const).inter
        (hc.isClosed.preimage (continuous_const.smul continuous_id)))
      (fun u h => by simpa [mem_sphere] using h.1)
  have hd : IsCompact D := hu.image O.continuous.norm
  have lift (x : E) (hx : x ∈ K) (hnx : ‖x‖ = M) : M⁻¹ • x ∈ U := by
    refine ⟨by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hm,hnx,hm.ne'],
      by simpa [smul_smul,hm.ne'] using hx⟩
  obtain ⟨x₀,h₀,hn₀⟩ := hn
  obtain ⟨u,⟨hu,hMu⟩,huv⟩ := hd.sInf_mem ((show U.Nonempty from ⟨_, lift x₀ h₀ hn₀⟩).image _)
  change (∀ x ∈ K, ‖x‖ = M → ε < ‖O x‖) ↔ ε < M * sInf D
  constructor
  · intro h
    have hs := h _ hMu (by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hm,hu])
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hm,huv] using hs
  · intro h x hx hnx
    have hle := csInf_le hd.bddBelow (mem_image_of_mem (fun z => ‖O z‖) (lift x hx hnx))
    have hlt := h.trans_le (mul_le_mul_of_nonneg_left hle hm.le)
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hm,← mul_assoc,hm.ne'] using hlt

/-- Proposition 3.3, including the original covariance class and its sampling gain. -/
theorem covariance_noise_threshold {n m : ℕ} (A : Endom n) (k : Fin n)
    (O : ScalarPrice.Space n →L[ℝ] ScalarPrice.Space m) {δ M ε : ℝ}
    (hA : A.IsPositive) (hδ : 0 ≤ δ) (hM : 0 < M) (hε : 0 ≤ ε) :
    let K := covarianceClass A k δ M
    let I := ContinuousLinearMap.id ℝ (ScalarPrice.Space n)
    (VectorRisk.risk K O I ε < M ↔ VectorRisk.linearRisk K O I ε < M) ∧
    (VectorRisk.linearRisk K O I ε < M ↔ ε < M * samplingGain K O M) := by
  let K := covarianceClass A k δ M
  have hc : IsCompact K := covarianceClass_compact
  obtain ⟨x,hx,hnx⟩ := covarianceClass_boundary_nonempty (k := k) hA hδ hM.le
  have h := fullState_gain_iff_boundary O hc ⟨x,hx⟩ hM hε (fun _ hv => hv.1)
    (fun _ hv => covarianceClass_neg hv)
  exact ⟨h.1,h.2.trans (boundary_iff_samplingGain O hc ⟨x,hx,hnx⟩ hM)⟩

end Paper
