import ScalarPrice.Basic

open Set

noncomputable section
namespace ScalarPrice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private def fiberValues (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ)
    (ε : ℝ) (y : F) : Set ℝ :=
  T '' (K ∩ {x | ‖y - O x‖ ≤ ε})

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem compact_fiberValues {K : Set E} (hK : IsCompact K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) (ε : ℝ) (y : F) :
    IsCompact (fiberValues K O T ε y) := by
  exact (hK.inter_right (isClosed_le (continuous_const.sub O.continuous).norm
    continuous_const)).image T.continuous

omit [FiniteDimensional ℝ E] in
/-- A fixed lower sentinel permits the upper fiber endpoint to be defined and
Borel on the entire observation space, including infeasible observations. -/
private theorem measurable_upper {K : Set E} (hK : IsCompact K)
    (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) (ε L : ℝ) :
    Measurable (fun y => sSup (insert L (fiberValues K O T ε y))) := by
  apply measurable_of_Ici
  intro b
  let S := fun y => insert L (fiberValues K O T ε y)
  have hS (y : F) : IsCompact (S y) := (compact_fiberValues hK O T ε y).insert L
  have hn (y : F) : (S y).Nonempty := ⟨L, mem_insert _ _⟩
  by_cases hb : b ≤ L
  · have heq : (fun y => sSup (S y)) ⁻¹' Ici b = univ := by
      apply eq_univ_of_forall
      intro y
      exact hb.trans (le_csSup (hS y).bddAbove (mem_insert _ _))
    change MeasurableSet ((fun y => sSup (S y)) ⁻¹' Ici b)
    rw [heq]
    exact MeasurableSet.univ
  · let A := K ∩ T ⁻¹' Ici b
    let B := Metric.closedBall (0 : F) ε
    let obs : E × F → F := fun p => O p.1 + p.2
    have hc : IsCompact (obs '' (A ×ˢ B)) :=
      ((hK.inter_right (isClosed_Ici.preimage T.continuous)).prod
        (isCompact_closedBall (0 : F) ε)).image
        ((O.continuous.comp continuous_fst).add continuous_snd)
    have heq : (fun y => sSup (S y)) ⁻¹' Ici b = obs '' (A ×ˢ B) := by
      ext y
      change b ≤ sSup (S y) ↔ _
      constructor
      · intro hy
        rcases (hS y).sSup_mem (hn y) with h | ⟨x, ⟨hx, he⟩, hval⟩
        · exact (hb (h ▸ hy)).elim
        · refine ⟨(x, y - O x), ⟨⟨hx, show b ≤ T x from hval.symm ▸ hy⟩, ?_⟩, ?_⟩
          · simpa [B, Metric.mem_closedBall] using he
          · dsimp [obs]
            abel
      · rintro ⟨⟨x,e⟩, ⟨⟨hx,hb'⟩,he⟩, rfl⟩
        change b ≤ T x at hb'
        refine hb'.trans (le_csSup (hS _).bddAbove (mem_insert_of_mem _ ?_))
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        change ‖O x + e - O x‖ ≤ ε
        simpa [B, Metric.mem_closedBall] using he
    change MeasurableSet ((fun y => sSup (S y)) ⁻¹' Ici b)
    rw [heq]
    exact hc.isClosed.measurableSet

omit [FiniteDimensional ℝ E] in
theorem risk_eq_ambiguity {K : Set E} {O : E →L[ℝ] F} {T : E →L[ℝ] ℝ} {ε : ℝ}
    (hK : IsCompact K) (hne : K.Nonempty) (hε : 0 ≤ ε) :
    risk K O T ε = ambiguity (halfDiff K) O T ε := by
  classical
  let H := T '' {h | h ∈ halfDiff K ∧ ‖O h‖ ≤ ε}
  let a := sSup H
  obtain ⟨L, hL⟩ := (hK.image T.continuous).bddBelow
  obtain ⟨U, hU⟩ := (hK.image T.continuous).bddAbove
  have hlo {x : E} (hx : x ∈ K) : L ≤ T x := hL (mem_image_of_mem T hx)
  have hhi {x : E} (hx : x ∈ K) : T x ≤ U := hU (mem_image_of_mem T hx)
  have hbdd : BddAbove H := by
    refine ⟨(U - L) / 2, ?_⟩
    rintro _ ⟨h, ⟨⟨x,hx,z,hz,rfl⟩,_⟩,rfl⟩
    simp only [map_smul, map_sub, smul_eq_mul]
    linarith [hhi hx, hlo hz]
  obtain ⟨x₀,h₀⟩ := hne
  have hzH : 0 ∈ H := by
    refine ⟨0, ⟨⟨x₀,h₀,x₀,h₀,by simp⟩, by simpa using hε⟩, by simp⟩
  have ha : 0 ≤ a := le_csSup hbdd hzH
  have hdiff {x z : E} (hx : x ∈ K) (hz : z ∈ K) {y : F}
      (hxy : ‖y - O x‖ ≤ ε) (hzy : ‖y - O z‖ ≤ ε) : T x - T z ≤ 2*a := by
    let h : E := (2:ℝ)⁻¹ • (x-z)
    have hoh : ‖O h‖ ≤ ε := by
      have hex : O x - O z = -(y - O x) + (y - O z) := by abel
      have hh : ‖O x - O z‖ ≤ ε + ε := by
        rw [hex]
        exact (norm_add_le _ _).trans (add_le_add (by simpa only [norm_neg] using hxy) hzy)
      simp only [h, map_smul, map_sub, norm_smul, Real.norm_eq_abs]
      norm_num
      linarith
    have hh : T h ≤ a := le_csSup hbdd ⟨h, ⟨⟨x,hx,z,hz,rfl⟩, hoh⟩, rfl⟩
    simp only [h,map_smul,map_sub,smul_eq_mul] at hh
    linarith
  let S := fun y => insert L (fiberValues K O T ε y)
  let f : F → ℝ := fun y => sSup (S y) - a
  have hf : Measurable f := (measurable_upper hK O T ε L).sub measurable_const
  have hbounds : Bounds K O T ε f a := by
    refine ⟨ha, ?_⟩
    intro x hx e he
    let y := O x + e
    have hxy : ‖y - O x‖ ≤ ε := by simpa [y] using he
    have hc : IsCompact (S y) := (compact_fiberValues hK O T ε y).insert L
    have hxS : T x ∈ S y := mem_insert_of_mem _ ⟨x, ⟨hx, hxy⟩, rfl⟩
    have low := le_csSup hc.bddAbove hxS
    have up : sSup (S y) ≤ T x + 2*a := by
      apply csSup_le ⟨_,hxS⟩
      rintro v (rfl | ⟨z,⟨hz,hzy⟩,rfl⟩)
      · linarith [hlo hx]
      · linarith [hdiff hz hx hzy hxy]
    change |sSup (S y) - a - T x| ≤ a
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let R := {r | ∃ g : F → ℝ, Measurable g ∧ Bounds K O T ε g r}
  have haR : a ∈ R := ⟨f,hf,hbounds⟩
  change sInf R = a
  have hRbdd : BddBelow R := by
    refine ⟨0, ?_⟩
    rintro r ⟨g,hg,h⟩
    exact h.1
  apply le_antisymm (csInf_le hRbdd haR)
  apply le_csInf ⟨_,haR⟩
  rintro r ⟨g,_,_,hg⟩
  apply csSup_le ⟨_,hzH⟩
  rintro _ ⟨h,⟨⟨x,hx,z,hz,rfl⟩,hh⟩,rfl⟩
  let d := O ((2:ℝ)⁻¹ • (x - z))
  have hid : O x + -d = O z + d := by
    dsimp [d]
    simp only [map_smul, map_sub, smul_sub]
    module
  have hxg := (abs_le.mp (hg x hx (-d) (by simpa [d] using hh))).1
  have hzg := (abs_le.mp (hg z hz d hh)).2
  rw [hid] at hxg
  simp only [map_smul,map_sub,smul_eq_mul]
  linarith

end ScalarPrice
