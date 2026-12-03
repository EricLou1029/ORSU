import Paper.Model
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-! Volumetric sphere net with the exact dimension used in Proposition 11.1. -/
noncomputable section
namespace Paper.CubeRecovery
open Metric MeasureTheory Set ScalarPrice
open scoped ENNReal NNReal RealInnerProductSpace Function

private theorem packing_finite {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (hc : IsCompact S) {r : ℝ≥0} (hr : 0<r) : packingNumber r S ≠ ⊤ := by
  obtain ⟨A,_,hf,ha⟩ := exists_finite_isCover_of_isCompact (by positivity : r/2 ≠ 0) hc
  have hh := packingNumber_two_mul_le_externalCoveringNumber (r/2) S
  rw [show 2*(r/2)=r by ring] at hh
  exact ((hh.trans ha.externalCoveringNumber_le_encard).trans_lt hf.encard_lt_top).ne

private theorem volume_ratio {s : ℕ} (x : Space s) {r : ℝ} (hr : 0<r) :
    volume.real (ball x r) = r^s * volume.real (ball (0 : Space s) 1) := by
  simp [measureReal_def,Measure.addHaar_ball_of_pos volume x hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- A net on the sphere itself, with the original bound before integer rounding. -/
theorem sphere_net (s : ℕ) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ N : Finset (Space s), (∀ u ∈ N, ‖u‖ = 1) ∧
      (∀ v : Space s, ‖v‖=1 → ∃ u ∈ N, dist v u ≤ ρ) ∧
      (N.card:ℝ) ≤ (1+2/ρ)^s := by
  classical
  let r : ℝ≥0 := ⟨ρ,hρ.le⟩
  let S := sphere (0 : Space s) 1
  have top : packingNumber r S ≠ ⊤ := packing_finite (isCompact_sphere ..) hρ
  let A := maximalSeparatedSet r S
  have hf : A.Finite := Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet top).trans_ne top)
  let : Fintype A := hf.fintype
  have unit (u : A) : ‖u.val‖=1 := by
    simpa [S] using (maximalSeparatedSet_subset u.property : u.val ∈ S)
  refine ⟨hf.toFinset,fun u hu => unit ⟨u,hf.mem_toFinset.mp hu⟩,?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,hd⟩ := isCover_maximalSeparatedSet top (show v∈S by simpa [S] using hv)
    refine ⟨u,hf.mem_toFinset.mpr hu,?_⟩
    exact_mod_cast (show nndist v u ≤ r by exact_mod_cast hd)
  · let B := fun u : A => ball u.val (ρ/2)
    have dis : Pairwise (Disjoint on B) := by
      intro i j hij
      have ep := isSeparated_maximalSeparatedSet (ε:=r) (A:=S) i.property j.property
        (fun he => hij (Subtype.ext he))
      have sep : r < nndist i.val j.val := ENNReal.coe_lt_coe.mp (by
        simpa only [←edist_nndist] using ep)
      apply ball_disjoint_ball; change _ ≤ (nndist i.val j.val : ℝ)
      have hh : ρ < (nndist i.val j.val : ℝ) := by exact_mod_cast sep
      linarith
    have sub : (⋃ i, B i) ⊆ ball (0 : Space s) (1+ρ/2) := by
      intro z hz
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      have htri := dist_triangle z i.val 0
      rw [dist_zero_right i.val,unit] at htri
      exact lt_of_le_of_lt htri (by linarith [show dist z i.val < ρ/2 from hi])
    have measure := measureReal_mono (μ:=volume) sub (measure_ball_lt_top ..).ne
    rw [measureReal_iUnion_fintype dis (fun _ => measurableSet_ball)
      (fun _ => (measure_ball_lt_top ..).ne)] at measure
    let V := volume.real (ball (0 : Space s) 1)
    have vp : 0<V := ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne'
      (measure_ball_lt_top ..).ne
    have hp : 0<ρ/2 := by positivity
    simp only [B,volume_ratio _ hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      volume_ratio _ (show 0<1+ρ/2 by linarith)] at measure
    have hc : (Fintype.card A:ℝ)*(ρ/2)^s ≤ (1+ρ/2)^s :=
      (mul_le_mul_iff_left₀ vp).mp (by simpa only [V,mul_assoc] using measure)
    have eq : 1+ρ/2 = (1+2/ρ)*(ρ/2) := by field_simp; ring
    rw [eq,mul_pow] at hc
    have ans := (mul_le_mul_iff_left₀ (pow_pos hp s)).mp hc
    simpa [A,Set.Finite.card_toFinset] using ans

/-- Repeating directions as needed gives exactly the dimension of the reported
observation. The lower inequality follows from the chord identity on the sphere. -/
theorem sphere_rows {s : ℕ} (hs : 0<s) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ u : Fin ⌈(1+2/ρ)^s⌉₊ → Space s, (∀ j, ‖u j‖=1) ∧
      ∀ v, ∃ j, (1-ρ^2/2)*‖v‖ ≤ ⟪u j,v⟫ := by
  classical
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨N,hu,cover,card⟩ := sphere_net s hρ
  have hN : N.Nonempty := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:Space s))).mpr (show (0:ℝ)≤1 by norm_num)
    obtain ⟨u,hu,_⟩ := cover x (by simpa using hx)
    exact ⟨u,hu⟩
  let d := ⌈(1+2/ρ)^s⌉₊
  have le : N.card ≤ d := by exact_mod_cast card.trans (Nat.le_ceil _)
  let u (i : Fin d) : Space s :=
    if h : i.val < N.card then ((Fintype.equivFin N).symm ⟨i.val,by simpa using h⟩).val
    else hN.choose
  have mem (i) : u i ∈ N := by
    dsimp [u]; split_ifs
    · exact Subtype.property _
    · exact hN.choose_spec
  have surj (x : Space s) (hx : x∈N) : ∃ i, u i=x := by
    let j := (Fintype.equivFin N) ⟨x,hx⟩
    have hj : j.val<N.card := by simpa using j.isLt
    refine ⟨⟨j.val,hj.trans_le le⟩,?_⟩
    dsimp only [u]; rw [dif_pos hj]
    exact congrArg Subtype.val ((Fintype.equivFin N).symm_apply_apply ⟨x,hx⟩)
  refine ⟨u,fun i => hu _ (mem i),?_⟩
  intro v
  by_cases hv : v=0
  · obtain ⟨i,_⟩ := surj hN.choose hN.choose_spec
    exact ⟨i,by simp [hv]⟩
  have pos := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖=1 := by simp [w,norm_smul,pos.ne']
  obtain ⟨x,hx,hnear⟩ := cover w hw
  obtain ⟨i,hi⟩ := surj x hx
  have diff := pow_le_pow_left₀ (dist_nonneg : 0≤dist w x) hnear 2
  rw [dist_eq_norm,norm_sub_sq_real,hw,hu x hx,real_inner_comm x w] at diff
  have lower : 1-ρ^2/2 ≤ ⟪x,w⟫ := by linarith
  have eq : ‖v‖ • w=v := by simp [w,smul_smul,pos.ne']
  refine ⟨i,?_⟩
  rw [hi,mul_comm,←eq] 
  simpa [norm_smul,abs_of_pos pos,hw,real_inner_smul_right] using mul_le_mul_of_nonneg_left lower pos.le

end Paper.CubeRecovery
