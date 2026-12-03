import Paper.Plateau
import Paper.GeometryCheck

/-! Realizable differences, Lemma B.2 in the manuscript. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace

variable {n : ℕ} {A C : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

private def frameMultiplier (v : Fin n → Space n) (d : Fin n → ℝ) : Endom n :=
  ∑ i, d i • InnerProductSpace.rankOne ℝ (v i) (v i)

private theorem multiplier_eigen (hv : Orthonormal ℝ v) (d : Fin n → ℝ) (i : Fin n) :
    frameMultiplier v d (v i) = d i • v i := by
  classical
  unfold frameMultiplier
  rw [sum_apply,Finset.sum_eq_single i]
  · simp [InnerProductSpace.rankOne_apply,hv.norm_eq_one]
  · intro j _ hji
    simp [InnerProductSpace.rankOne_apply,orthonormal_iff_ite.mp hv,hji]
  · simp

private theorem multiplier_positive (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (frameMultiplier v d).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ (fun i _ =>
    (InnerProductSpace.isPositive_rankOne_self (𝕜 := ℝ) (v i)).smul_of_nonneg (hd i))

private theorem frame_ext (hv : Orthonormal ℝ v) {B D : Endom n}
    (he : ∀ i, B (v i) = D (v i)) : B = D := by
  apply ContinuousLinearMap.ext
  intro x
  have rep : ∑ i, ⟪v i,x⟫ • v i = x := by simpa using (frameBasis hv).sum_repr' x
  rw [← rep, map_sum, map_sum]
  simp only [map_smul, he]

/-- The positive part of the cutoff deficit, diagonal in the nominal ordered eigenframe. -/
def spectralDeficit (v : Fin n → Space n) (a : Fin n → ℝ) (k : Fin n) : Endom n :=
  frameMultiplier v (fun i => max (a k - a i) 0)

theorem spectralDeficit_eigen (hv : Orthonormal ℝ v) (k i : Fin n) :
    spectralDeficit v a k (v i) = max (a k-a i) 0 • v i :=
  multiplier_eigen hv _ _

private def aboveSpan (v : Fin n → Space n) (k : Fin n) :=
  Submodule.span ℝ (v '' Iio k)

private theorem above_orth {k : Fin n} {z : Space n}
    (h : ∀ i < k, ⟪v i,z⟫ = 0) : z ∈ (aboveSpan v k)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  have inc : aboveSpan v k ≤ LinearMap.ker (innerSL ℝ z).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (real_inner_comm _ _).trans (h i hi)
  intro p hp
  exact (real_inner_comm _ _).trans (inc hp)

private theorem cutoff_witness (hC : C.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) (x y : Space n) (hxy : x-y ∈ aboveSpan v k)
    (he : ∀ i < k, C (v i) = a i • v i) (hy : C y = a k • y)
    (hcap : ∀ z ∈ (aboveSpan v k)ᗮ, ⟪z,C z⟫ ≤ a k * ‖z‖^2) :
    ∃ w c, OrderedFrame C w c ∧ ∀ i, k < i → ⟪w i,x⟫ = 0 := by
  have hs := hC.toLinearMap.isSymmetric
  have hn : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  let w := hs.eigenvectorBasis hn
  let c := hs.eigenvalues hn
  have hw : OrderedFrame C w c :=
    ⟨w.orthonormal,hs.eigenvalues_antitone hn,hs.apply_eigenvectorBasis hn⟩
  obtain ⟨z,hz,hzW,hzv⟩ := common_vector hw.1 v k
  have low : c k * ‖z‖^2 ≤ ⟪z,C z⟫ := by
    rw [← frame_parseval hw.1 z,Finset.mul_sum,frame_rayleigh hw]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ≤ k
    · exact mul_le_mul_of_nonneg_right (hw.2.1 hi) (sq_nonneg _)
    · simp [(mem_leadingSpan_iff hw.1 k z).mp hzW i (lt_of_not_ge hi)]
  have hcut : c k ≤ a k :=
    le_of_mul_le_mul_right (low.trans (hcap z (above_orth hzv))) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  have tail (i) (hi : c i < c k) : ⟪w i,x⟫ = 0 := by
    have orth {p : Space n} {s : ℝ} (hp : C p = s • p) (hs : a k ≤ s) : ⟪w i,p⟫ = 0 := by
      have same := hC.inner_left_eq_inner_right (w i) p
      rw [hw.2.2,hp,real_inner_smul_left,real_inner_smul_right] at same
      exact (mul_eq_zero.mp (show (c i-s)*⟪w i,p⟫=0 by linarith)).resolve_left
        (sub_ne_zero.mpr (hi.trans_le (hcut.trans hs)).ne)
    have inc : aboveSpan v k ≤ LinearMap.ker (innerSL ℝ (w i)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact orth (he j hj) (hf.2.1 (le_of_lt hj))
    have hp : ⟪w i,x-y⟫ = 0 := inc hxy
    rw [inner_sub_right,orth hy le_rfl,sub_zero] at hp
    exact hp
  obtain ⟨u,hu,hux⟩ := rotate_cutoff hC hw k x tail
  exact ⟨u,c,hu,hux⟩

/-- Completion of a state using its component perpendicular to the first `k.val` eigenvectors. -/
private theorem projected_deficit_witness (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {x : Space n} {δ M : ℝ} (hd : 0 ≤ δ) (hm : ‖x‖ ≤ M)
    (budget : (2 / Real.sqrt 3) * ‖spectralDeficit v a k x‖ ≤
      δ * ‖(aboveSpan v k)ᗮ.starProjection x‖) : x ∈ covarianceClass A k δ M := by
  classical
  let U := aboveSpan v k
  let y := Uᗮ.starProjection x
  let D := spectralDeficit v a k
  let H := frameMultiplier v (fun i => max (a i - a k) 0)
  let Iτ : Endom n := a k • ContinuousLinearMap.id ℝ _
  have hyU : y ∈ Uᗮ := (Uᗮ.orthogonalProjectionOnto x).property
  have hp : x-y ∈ U := by
    simp [y]
  have hgen (i : Fin n) (hi : i < k) : v i ∈ U := Submodule.subset_span ⟨i,hi,rfl⟩
  have ha (i : Fin n) : 0 ≤ a i := by
    simpa [hf.2.2,real_inner_smul_left,real_inner_self_eq_norm_sq,hf.1.norm_eq_one]
      using hA.inner_nonneg_left (v i)
  have dEig (i : Fin n) : D (v i) = max (a k - a i) 0 • v i :=
    multiplier_eigen hf.1 _ _
  have hEig (i : Fin n) : H (v i) = max (a i - a k) 0 • v i :=
    multiplier_eigen hf.1 _ _
  have dHigh (i : Fin n) (hi : i < k) : D (v i) = 0 := by
    rw [dEig,max_eq_right (sub_nonpos.mpr (hf.2.1 hi.le)),zero_smul]
  have dU : U ≤ LinearMap.ker D.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact dHigh i hi
  have hLow (z : Space n) (hz : z ∈ Uᗮ) : H z = 0 := by
    change (∑ i, max (a i-a k) 0 • InnerProductSpace.rankOne ℝ (v i) (v i)) z = 0
    rw [sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i < k
    · simp [InnerProductSpace.rankOne_apply,(U.mem_orthogonal _).mp hz _ (hgen i hi)]
    · simp [max_eq_right (sub_nonpos.mpr (hf.2.1 (le_of_not_gt hi)))]
  have hD : D.IsPositive := multiplier_positive _ (fun _ => le_max_right _ _)
  have hH : H.IsPositive := multiplier_positive _ (fun _ => le_max_right _ _)
  have capD : (Iτ-D).IsPositive := by
    have eq : Iτ-D = frameMultiplier v (fun i => min (a i) (a k)) := by
      apply frame_ext hf.1
      intro i
      change a k • v i - D (v i) = _
      rw [dEig,multiplier_eigen hf.1, ← sub_smul]
      congr 1
      grind
    rw [eq]
    exact multiplier_positive _ (fun i => le_min (ha i) (ha k))
  have splitA : A = H + (Iτ-D) := by
    apply frame_ext hf.1
    intro i
    change A (v i) = H (v i) + (a k • v i - D (v i))
    rw [hf.2.2,hEig,dEig,← sub_smul,← add_smul]
    congr 1
    grind
  by_cases hy : y = 0
  · have hxU : x ∈ U := by simpa [hy] using hp
    have hinc : U ≤ leadingSpan v k := Submodule.span_mono (image_mono Iio_subset_Iic_self)
    exact ⟨hm,A,hA,by simpa using hd,v,a,hf,(mem_leadingSpan_iff hf.1 k x).mp (hinc hxU)⟩
  let u := NormedSpace.normalize y
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hy
  have huU : u ∈ Uᗮ := Uᗮ.smul_mem _ hyU
  obtain ⟨J,hJ,hcap,hJu,hker,hdist⟩ :=
    PaperGeometry.capped_compression_kernel D (a k) u hD capD hu
  let C := H + (Iτ - J)
  have hC : C.IsPositive := hH.add hcap
  have hDy : D x = D y := by
    have h : D (x-y) = 0 := dU hp
    rwa [map_sub,sub_eq_zero] at h
  have close : ‖C-A‖ ≤ δ := by
    have eq : C-A = -(J-D) := by rw [splitA]; dsimp [C]; abel
    rw [eq,norm_neg]
    apply hdist.trans
    have eq : ‖D u‖ = ‖y‖⁻¹ * ‖D y‖ := by
      simp [u,NormedSpace.normalize,norm_smul]
    rw [eq]
    rw [← hDy, mul_comm ‖y‖⁻¹, ← div_eq_mul_inv, ← mul_div_assoc]
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr budget
  have jy : J y = 0 := by
    calc J y = J (‖y‖ • u) := congrArg J (NormedSpace.norm_smul_normalize y).symm
         _ = 0 := by simp [hJu]
  have hyC : C y = a k • y := by simp [C,Iτ,hLow y hyU,jy]
  have hiC (i : Fin n) (hi : i < k) : C (v i) = a i • v i := by
    have ji := hker (v i) ((U.mem_orthogonal' _).mp huU _ (hgen i hi)) (dHigh i hi)
    change H (v i) + (a k • v i - J (v i)) = _
    rw [hEig,ji,sub_zero,max_eq_left (sub_nonneg.mpr (hf.2.1 hi.le)),← add_smul,sub_add_cancel]
  have capC (z : Space n) (hz : z ∈ Uᗮ) : ⟪z,C z⟫ ≤ a k * ‖z‖^2 := by
    change ⟪z,H z + (a k • z - J z)⟫ ≤ _
    rw [hLow z hz,zero_add,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linarith only [hJ.inner_nonneg_right z]
  exact ⟨hm,C,hC,close,cutoff_witness hC hf k x y hp hiC hyC capC⟩

/-- Every vector obeying the weighted budget in Lemma B.2 is half the difference of
two states in the original covariance uncertainty class. -/
theorem realizable_differences (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k : Fin n) {δ M : ℝ} (hδ : 0 < δ) (z : Space n)
    (budget : 2*‖z‖ + (2 / (Real.sqrt 3 * δ)) * ‖spectralDeficit v a k z‖ ≤ M) :
    z ∈ halfDiff (covarianceClass A k δ M) := by
  let Q := (aboveSpan v k)ᗮ.starProjection
  let D := spectralDeficit v a k
  have hk : v k ∈ (aboveSpan v k)ᗮ := above_orth (fun i hi => by
    rw [orthonormal_iff_ite.mp hf.1,if_neg (ne_of_lt hi)])
  have qk : Q (v k) = v k := Submodule.starProjection_eq_self_iff.mpr hk
  have dk : D (v k) = 0 := by
    change frameMultiplier v _ (v k) = 0
    rw [multiplier_eigen hf.1]
    simp
  have side (w : Space n) (hb : 2*‖w‖ + (2 / (Real.sqrt 3 * δ)) * ‖D w‖ ≤ M) :
      (M-‖w‖) • v k + w ∈ covarianceClass A k δ M := by
    let t := M-‖w‖
    have hbudget : 0 ≤ (2 / (Real.sqrt 3 * δ)) * ‖D w‖ := by positivity
    have ht : 0 ≤ t := by dsimp [t]; linarith [norm_nonneg w]
    have htN : ‖t • v k‖ = t := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hf.1.norm_eq_one,mul_one]
    apply projected_deficit_witness hA hf k hδ.le
    · exact (norm_add_le _ _).trans (by rw [htN]; dsimp [t]; linarith)
    · change (2 / Real.sqrt 3)*‖D (t • v k+w)‖ ≤ δ*‖Q (t • v k+w)‖
      rw [map_add,map_smul,dk,smul_zero,zero_add,map_add,map_smul,qk]
      have hQ := (aboveSpan v k)ᗮ.norm_starProjection_apply_le w
      have low : M-2*‖w‖ ≤ ‖t • v k + Q w‖ := by
        have h1 := norm_sub_le (t • v k + Q w) (Q w)
        rw [add_sub_cancel_right,htN] at h1
        change ‖Q w‖ ≤ ‖w‖ at hQ
        dsimp [t] at h1
        linarith
      have hb' : (2 / (Real.sqrt 3 * δ)) * ‖D w‖ ≤ ‖t • v k + Q w‖ := by linarith only [low,hb]
      have eq : (2 / Real.sqrt 3)*‖D w‖ = δ*((2 / (Real.sqrt 3 * δ))*‖D w‖) := by
        field_simp
      rw [eq]
      exact mul_le_mul_of_nonneg_left hb' hδ.le
  have plus := side z budget
  have minus := side (-z) (by simpa [D] using budget)
  rw [norm_neg] at minus
  exact ⟨_,plus,_,minus,by module⟩

end Paper



