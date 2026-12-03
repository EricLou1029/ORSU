import ScalarPrice
import Paper.SharpExtension

/-! The scalar risk and common-datum consequences of the outer body in §6. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem joint_price_three {n : ℕ} {K C : Set (Space n)}
    (hk : IsCompact K) (nk : K.Nonempty) (sk : ∀ x ∈ K, -x ∈ K)
    (star : StarConvex ℝ 0 K) (outer : convexHull ℝ K ⊆ C)
    (inner : ∀ x ∈ C, (3:ℝ)⁻¹ • x ∈ halfDiff K) :
    allPrice K ≤ 3 ∧ dilationPrice K ≤ 3 := by
  have hp := exact_scalar_linearization_price hk nk sk star
  have h := iInf_le (fun b : {b : ℝ // 1 ≤ b ∧ ∀ x ∈ convexHull ℝ K, b⁻¹ • x ∈ halfDiff K} =>
    ENNReal.ofReal b.val) ⟨3,by norm_num,fun x hx => inner x (outer hx)⟩
  have d : dilationPrice K ≤ 3 := by simpa [dilationPrice] using h
  exact ⟨(hp.1.trans hp.2.1).le.trans d,d⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem outer_signed_max {C : Set E} (hc : IsCompact C) (hz : 0 ∈ C)
    (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) {e : ℝ} (he : 0 ≤ e) :
    ∃ x ∈ C, ‖O x‖ ≤ e ∧ T x = ambiguity C O T e := by
  let S := {x | x ∈ C ∧ ‖O x‖ ≤ e}
  have h : IsCompact S := hc.inter_right (isClosed_le O.continuous.norm continuous_const)
  obtain ⟨x,hx,hm⟩ := h.exists_isMaxOn (show S.Nonempty from ⟨0,hz,by simpa using he⟩)
    T.continuous.continuousOn
  refine ⟨x,hx.1,hx.2,le_antisymm (le_csSup (h.image T.continuous).bddAbove (mem_image_of_mem T hx)) ?_⟩
  exact csSup_le (⟨T x,mem_image_of_mem T hx⟩) (by rintro _ ⟨z,hz,rfl⟩; exact hm hz)

theorem joint_scalar_comparison {K C : Set E} (hk : IsCompact K) (nk : K.Nonempty)
    (sk : ∀ x ∈ K, -x ∈ K) (hc : IsCompact C) (cc : Convex ℝ C) (sc : ∀ x ∈ C, -x ∈ C)
    (outer : convexHull ℝ K ⊆ C) (inner : ∀ x ∈ C, (3:ℝ)⁻¹ • x ∈ halfDiff K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    linearRisk K O T ε ≤ linearRisk C O T ε ∧ linearRisk C O T ε ≤ 3*risk K O T (ε/3) ∧
    ambiguity C O T (3*ε)/3 ≤ risk K O T ε ∧ risk K O T ε ≤ ambiguity C O T ε ∧
    ∃ x ∈ C, ‖O x‖ ≤ 3*ε ∧ T x = ambiguity C O T (3*ε) ∧
      ∃ a ∈ K, ∃ b ∈ K, (3:ℝ)⁻¹ • x = (2:ℝ)⁻¹ • (a-b) ∧
        ∃ e₁ e₂ : F, ‖e₁‖≤ε ∧ ‖e₂‖≤ε ∧ O a+e₁=O b+e₂ := by
  have h0 := halfDiff_subset_hull sk (halfDiff_zero nk)
  have c0 := outer h0
  have linK := linearRisk_eq_ambiguity (O := O) (T := T) hk nk sk he
  have linC := linearRisk_eq_ambiguity (O := O) (T := T) hc ⟨0,c0⟩ sc he
  rw [cc.convexHull_eq] at linC
  have mono {S : Set E} (hs : 0 ∈ S) (hsc : S ⊆ C) :
      ambiguity S O T ε ≤ ambiguity C O T ε := by
    have hcmp : IsCompact {x | x ∈ C ∧ ‖O x‖ ≤ ε} := hc.inter_right (isClosed_le O.continuous.norm continuous_const)
    apply csSup_le (s := T '' {x | x ∈ S ∧ ‖O x‖ ≤ ε}) ⟨T 0,0,⟨hs,by simpa using he⟩,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact le_csSup (hcmp.image T.continuous).bddAbove (mem_image_of_mem T ⟨hsc hx.1,hx.2⟩)
  have lower {r : ℝ} (hr : 0 ≤ r) : ambiguity C O T r ≤ 3*risk K O T (r/3) := by
    obtain ⟨x,hx,ox,tx⟩ := outer_signed_max hc c0 O T hr
    have go : ‖O ((3:ℝ)⁻¹ • x)‖ ≤ r/3 := by
      rw [map_smul,norm_smul]; norm_num; linarith
    have h := (VectorRisk.scalarRisk_ambiguity_max hk nk O T (by linarith : 0 ≤ r/3)).2
      (mem_image_of_mem (fun x => |T x|) ⟨inner _ hx,go⟩)
    rw [map_smul,smul_eq_mul,abs_mul] at h
    norm_num at h
    linarith [le_abs_self (T x)]
  refine ⟨linK.trans_le ((mono h0 outer).trans linC.symm.le),linC.trans_le (lower he),?_,?_,?_⟩
  · have h := lower (by positivity : 0 ≤ 3*ε)
    rw [show 3*ε/3=ε by ring] at h
    linarith
  · rw [risk_eq_ambiguity hk nk he]
    exact mono (halfDiff_zero nk) ((halfDiff_subset_hull sk).trans outer)
  · obtain ⟨x,hx,ox,tx⟩ := outer_signed_max hc c0 O T (by positivity : 0 ≤ 3*ε)
    obtain ⟨a,ha,b,hb,hm⟩ := inner x hx
    let u := (3:ℝ)⁻¹ • x
    have ho : ‖O u‖ ≤ ε := by dsimp [u]; rw [map_smul,norm_smul]; norm_num; linarith
    have hu : O u = (2:ℝ)⁻¹ • (O a-O b) := by change O ((3:ℝ)⁻¹ • x) = _; rw [hm,map_smul,map_sub]
    refine ⟨x,hx,ox,tx,a,ha,b,hb,hm,-O u,O u,by simpa using ho,ho,?_⟩
    rw [hu]; module

end Paper
