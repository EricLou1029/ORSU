import Paper.VectorRisk
import ScalarPrice.Geometry

/-! Compatible fibers in Proposition 6.1 (rec:radius and rec:ambiguity). -/
noncomputable section
namespace Paper.VectorRisk
open Set Metric TopologicalSpace
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def fiber (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ) (y : F) : Set G :=
  T '' {x | x ∈ K ∧ ‖y-O x‖ ≤ ε}

open scoped Pointwise in
/-- Feasible data are exactly the observed states plus the closed noise ball. -/
theorem feasible_data_eq (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ) :
    {y | (fiber K O T ε y).Nonempty} = O '' K + closedBall (0:F) ε := by
  ext y
  constructor
  · rintro ⟨z,x,⟨hx,he⟩,_⟩
    exact ⟨O x, ⟨x,hx,rfl⟩, y-O x, by simpa [mem_closedBall] using he, by abel⟩
  · rintro ⟨_, ⟨x,hx,rfl⟩, e,he,rfl⟩
    refine ⟨T x, x, ⟨hx,?_⟩,rfl⟩
    simpa [mem_closedBall] using he

/-- Infimum of enclosing ball radii. -/
def fiberRadius (S : Set G) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c : G, ∀ z ∈ S, ‖c-z‖ ≤ r}

omit [NormedSpace ℝ G] in
private theorem radius_lower_bdd (S : Set G) :
    BddBelow {r : ℝ | 0 ≤ r ∧ ∃ c : G, ∀ z ∈ S, ‖c-z‖ ≤ r} := ⟨0, fun _ h => h.1⟩

omit [NormedSpace ℝ G] in
/-- This definition agrees with the manuscript's infimum of worst distances. -/
theorem fiberRadius_eq_iInf {S : Set G} (hc : IsCompact S) (hn : S.Nonempty) :
    fiberRadius S = ⨅ c : G, sSup ((fun z => ‖c-z‖) '' S) := by
  let v := fun c : G => sSup ((fun z => ‖c-z‖) '' S)
  have hb (c : G) : BddAbove ((fun z => ‖c-z‖) '' S) :=
    hc.bddAbove_image (continuous_const.sub continuous_id).norm.continuousOn
  have hp (c : G) : 0 ≤ v c := by
    obtain ⟨z,hz⟩ := hn
    exact (norm_nonneg _).trans (le_csSup (hb c) (mem_image_of_mem _ hz))
  have hfeas (c : G) : 0 ≤ v c ∧ ∃ a : G, ∀ z ∈ S, ‖a-z‖ ≤ v c :=
    ⟨hp c,c,fun z hz => le_csSup (hb c) (mem_image_of_mem _ hz)⟩
  refine le_antisymm (le_ciInf (fun c => csInf_le (radius_lower_bdd S) (hfeas c))) ?_
  apply le_csInf ⟨v 0,hfeas 0⟩
  rintro r ⟨_,c,hc'⟩
  have hv : v c ≤ r := csSup_le (hn.image _) (fun _ ⟨z,hz,h⟩ => h ▸ hc' _ hz)
  exact (ciInf_le (show BddBelow (range v) from ⟨0,fun _ ⟨c,h⟩ => h ▸ hp c⟩) c).trans hv

private theorem good_centers_measurable [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
    {K : Set E} (hK : IsCompact K) (O : E →L[ℝ] F) (T : E →L[ℝ] G) (ε : ℝ)
    (c : G) (r : ℝ) : MeasurableSet {y | ∀ z ∈ fiber K O T ε y, ‖c-z‖ < r} := by
  let A := K ∩ {x | r ≤ ‖c-T x‖}
  let B := closedBall (0:F) ε
  let f := fun p : E × F => O p.1 + p.2
  have hc : IsCompact (f '' (A ×ˢ B)) :=
    ((hK.inter_right (isClosed_le continuous_const (continuous_const.sub T.continuous).norm)).prod
      (isCompact_closedBall (0:F) ε)).image ((O.continuous.comp continuous_fst).add continuous_snd)
  have heq : {y | ∀ z ∈ fiber K O T ε y, ‖c-z‖ < r} = (f '' (A ×ˢ B))ᶜ := by
    ext y
    constructor
    · rintro h ⟨⟨x,e⟩,⟨⟨hx,hr⟩, he⟩,rfl⟩
      have : ‖e‖ ≤ ε := by simpa [B, mem_closedBall] using he
      exact (h _ ⟨x, ⟨hx,by simpa [f] using this⟩,rfl⟩).not_ge hr
    · intro h z hz
      obtain ⟨x, ⟨hx,he⟩,rfl⟩ := hz
      by_contra! hf
      exact h ⟨(x,y-O x),⟨⟨hx,hf⟩, by simpa [B,mem_closedBall] using he⟩, by simp [f]⟩
  rw [heq]
  exact hc.isClosed.isOpen_compl.measurableSet

/-- Every feasible datum contributes its Chebyshev radius, and a Borel decoder
can achieve every uniform tolerance strictly above their supremum. -/
theorem risk_eq_sup_fiberRadius [ProperSpace F] [SeparableSpace G]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G]
    {K : Set E} (hc : IsCompact K) (hn : K.Nonempty) (O : E →L[ℝ] F) (T : E →L[ℝ] G)
    {ε : ℝ} (hε : 0 ≤ ε) :
    risk K O T ε = sSup ((fun y => fiberRadius (fiber K O T ε y)) ''
      {y | (fiber K O T ε y).Nonempty}) := by
  classical
  let A := fun y => fiber K O T ε y
  let W := (fun y => fiberRadius (A y)) '' {y | (A y).Nonempty}
  obtain ⟨b,hb⟩ := hc.bddAbove_image T.continuous.norm.continuousOn
  let B := max 0 b
  have hfeas (y : F) : 0 ≤ B ∧ ∃ a : G, ∀ z ∈ A y, ‖a-z‖ ≤ B := by
    refine ⟨le_max_left _ _,0,?_⟩
    rintro _ ⟨x,⟨hx,_⟩,rfl⟩
    simpa only [zero_sub, norm_neg] using (hb (mem_image_of_mem _ hx)).trans (le_max_right 0 b)
  have hR (y : F) : 0 ≤ fiberRadius (A y) :=
    le_csInf ⟨B,hfeas y⟩ (fun _ h => h.1)
  have hBdd : BddAbove W := ⟨B, fun _ ⟨y,_,h⟩ => h ▸ csInf_le (radius_lower_bdd _) (hfeas y)⟩
  have hY (x : E) (hx : x ∈ K) : (A (O x)).Nonempty :=
    ⟨T x,x,⟨hx, by simpa using hε⟩, rfl⟩
  obtain ⟨x₀,hx₀⟩ := hn
  have hW : W.Nonempty := ⟨_,mem_image_of_mem _ (hY x₀ hx₀)⟩
  have hS : 0 ≤ sSup W := (hR _).trans (le_csSup hBdd (mem_image_of_mem _ (hY x₀ hx₀)))
  have hbounds : BddBelow {r | ∃ f : F → G, Measurable f ∧ bounds K O T ε f r} :=
    ⟨0,fun _ ⟨_,_,h⟩ => h.1⟩
  refine le_antisymm ?_ ?_
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    let d := denseSeq G
    let P := fun (n : ℕ) (y : F) => ∀ z ∈ A y, ‖d n-z‖ < r
    have hex (y : F) : ∃ n, P n y := by
      by_cases hy : (A y).Nonempty
      · have ha := (le_csSup hBdd (mem_image_of_mem _ hy)).trans_lt hr
        obtain ⟨a, ⟨_,c,hc'⟩, ha'⟩ := exists_lt_of_csInf_lt ⟨B,hfeas y⟩ ha
        obtain ⟨n,hn'⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq G) c (r-a) (by linarith)
        refine ⟨n,fun z hz => ?_⟩
        have hd : ‖d n - c‖ < r-a := by simpa [d,dist_eq_norm, norm_sub_rev] using hn'
        exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ c _) (by linarith [hc' _ hz])
      · exact ⟨0,fun z hz => (hy ⟨z,hz⟩).elim⟩
    let f := fun y => d (Nat.find (hex y))
    have hf : Measurable f := Measurable.find (fun _ => measurable_const)
      (fun n => good_centers_measurable hc O T ε (d n) r) hex
    refine csInf_le hbounds ⟨f,hf,hS.trans hr.le,fun x hx e he => ?_⟩
    exact ((Nat.find_spec (hex (O x+e))) _ ⟨x, ⟨hx,by simpa using he⟩,rfl⟩).le
  · have htriv : bounds K O T ε (fun _ => 0) B := by
      refine ⟨le_max_left _ _,fun x hx _ _ => ?_⟩
      simpa only [zero_sub, norm_neg] using (hb (mem_image_of_mem _ hx)).trans (le_max_right 0 b)
    change sSup W ≤ sInf {r | ∃ f : F → G, Measurable f ∧ bounds K O T ε f r}
    apply le_csInf (s := {r | ∃ f : F → G, Measurable f ∧ bounds K O T ε f r}) ⟨B,fun _ => 0,measurable_const,htriv⟩
    rintro r ⟨f,_,hf⟩
    apply csSup_le hW
    rintro _ ⟨y,_,rfl⟩
    apply csInf_le (radius_lower_bdd _)
    refine ⟨hf.1,f y,?_⟩
    rintro _ ⟨x,⟨hx,he⟩,rfl⟩
    simpa using hf.2 x hx (y-O x) he

section Ambiguity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace F] [MeasurableSpace G]

/-- Two compatible states producing a common noisy datum force error at
least half the norm of the difference of their targets. -/
theorem ambiguity_le_vector_risk {K : Set H} (hc : IsCompact K) (O : H →L[ℝ] F)
    (T : H →L[ℝ] G) {ε : ℝ} {h : H}
    (hm : h ∈ ScalarPrice.halfDiff K) (ho : ‖O h‖ ≤ ε) :
    ‖T h‖ ≤ risk K O T ε := by
  obtain ⟨b,hb⟩ := hc.bddAbove_image T.continuous.norm.continuousOn
  have hzero : bounds K O T ε (fun _ => 0) (max 0 b) := by
    refine ⟨le_max_left _ _,fun x hx _ _ => ?_⟩
    simpa only [zero_sub, norm_neg] using (hb (mem_image_of_mem _ hx)).trans (le_max_right 0 b)
  change _ ≤ sInf {r | ∃ f : F → G, Measurable f ∧ bounds K O T ε f r}
  apply le_csInf (s := {r | ∃ f : F → G, Measurable f ∧ bounds K O T ε f r}) ⟨max 0 b,fun _ => 0,measurable_const,hzero⟩
  rintro r ⟨f,_,hf⟩
  obtain ⟨x,hx,z,hz,rfl⟩ := hm
  let d := O ((2:ℝ)⁻¹ • (x-z))
  have hid : O x + -d = O z + d := by
    dsimp [d]
    simp only [map_smul,map_sub,smul_sub]
    module
  have h1 := hf.2 x hx (-d) (by simpa only [norm_neg] using ho)
  have h2 := hf.2 z hz d ho
  rw [hid,norm_sub_rev] at h1
  have h3 := (norm_sub_le_norm_sub_add_norm_sub (T x) (f (O z+d)) (T z)).trans (add_le_add h1 h2)
  simp only [map_smul,map_sub,norm_smul,Real.norm_eq_abs]
  norm_num
  linarith

/-- The maximum in (rec:ambiguity) exists and is a lower bound. -/
theorem ambiguity_max_le_vector_risk {K : Set H} (hc : IsCompact K) (hn : K.Nonempty)
    (O : H →L[ℝ] F) (T : H →L[ℝ] G) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ h ∈ ScalarPrice.halfDiff K, ‖O h‖ ≤ ε ∧
      IsGreatest ((fun x => ‖T x‖) '' {x | x ∈ ScalarPrice.halfDiff K ∧ ‖O x‖ ≤ ε}) ‖T h‖ ∧
      ‖T h‖ ≤ risk K O T ε := by
  let D := {x | x ∈ ScalarPrice.halfDiff K ∧ ‖O x‖ ≤ ε}
  have hD : IsCompact D := (ScalarPrice.halfDiff_compact hc).inter_right
    (isClosed_le O.continuous.norm continuous_const)
  have h0 : D.Nonempty := ⟨0, ScalarPrice.halfDiff_zero hn, by simpa using hε⟩
  obtain ⟨x,hx,hs⟩ := (hD.image T.continuous.norm).sSup_mem (h0.image (fun x => ‖T x‖))
  refine ⟨x,hx.1,hx.2,⟨mem_image_of_mem _ hx,?_⟩,ambiguity_le_vector_risk hc O T hx.1 hx.2⟩
  intro _ hz
  exact (le_csSup (hD.image T.continuous.norm).bddAbove hz).trans_eq hs.symm

end Ambiguity
end Paper.VectorRisk
