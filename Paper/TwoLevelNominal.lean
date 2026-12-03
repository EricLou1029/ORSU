import Paper.Spectrum

/-! The nominal two-level covariance and its multiplicity cutoff. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ}

def nominal (V : Submodule ℝ (Space n)) (a b : ℝ) : Endom n :=
  a • V.starProjection+b • Vᗮ.starProjection

theorem nominal_pos (V : Submodule ℝ (Space n)) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    (nominal V a b).IsPositive := by
  have pos (U : Submodule ℝ (Space n)) : U.starProjection.IsPositive :=
    (ContinuousLinearMap.isPositive_iff _).mpr ⟨U.starProjection_isSymmetric,fun x => U.re_inner_starProjection_nonneg x⟩
  exact ((pos V).smul_of_nonneg ha).add ((pos Vᗮ).smul_of_nonneg hb)

theorem nominal_tail (V : Submodule ℝ (Space n)) (a b : ℝ) (x : Space n) :
    nominal V a b x=a • x-(a-b) • Vᗮ.starProjection x := by
  change a • V.starProjection x+b • Vᗮ.starProjection x=_
  rw [Submodule.starProjection_orthogonal_val]; module

theorem nominal_head (V : Submodule ℝ (Space n)) (a b : ℝ) (x : Space n) :
    nominal V a b x=b • x+(a-b) • V.starProjection x := by
  rw [nominal_tail,Submodule.starProjection_orthogonal_val]; module

theorem nominal_spectrum (V : Submodule ℝ (Space n)) {a b : ℝ}
    {w : Fin n → Space n} {c : Fin n → ℝ} (hw : OrderedFrame (nominal V a b) w c)
    (i : Fin n) : c i=a ∨ c i=b := by
  let P := V.starProjection
  let u := w i
  have hu : u≠0 := fun h => by have h1 := hw.1.norm_eq_one i; change ‖u‖=1 at h1; simp [h] at h1
  have eq := (nominal_head V a b u).symm.trans (hw.2.2 i)
  change b • u+(a-b) • P u=c i • u at eq
  by_cases h : P u=0
  · rw [h,smul_zero,add_zero] at eq; exact Or.inr (smul_left_injective ℝ hu eq.symm)
  · have peq := congrArg P eq
    change P (_+_)=P (_ • u) at peq
    rw [map_add,map_smul,map_smul,map_smul] at peq
    have idem : P (P u)=P u := Submodule.starProjection_eq_self_iff.mpr (V.orthogonalProjectionOnto u).property
    rw [idem,←add_smul,show b+(a-b)=a by ring] at peq
    exact Or.inl (smul_left_injective ℝ h peq.symm)

/-- Retaining at most dim V coordinates always cuts at the top nominal level.
This also constructs the top eigenvalue needed by the rank-one witness. -/
theorem cutoff_value (V : Submodule ℝ (Space n)) {a b : ℝ} (hg : b<a) (hb : 0≤b)
    {w : Fin n → Space n} {c : Fin n → ℝ} (hw : OrderedFrame (nominal V a b) w c)
    (k : Fin n) (hd : k.val<Module.finrank ℝ V) : c k=a := by
  classical
  let f : V →ₗ[ℝ] (Iio k → ℝ) := LinearMap.pi fun j => (innerSL ℝ (w j.val)).toLinearMap.comp V.subtype
  have lt : Module.finrank ℝ (Iio k → ℝ)<Module.finrank ℝ V := by
    rw [Module.finrank_pi,←Nat.card_eq_fintype_card,←Finset.coe_Iio]
    change Nat.card ↥(Finset.Iio k)<_
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Fin.card_Iio] using hd
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=f) lt)
  have eqx : nominal V a b x=a • (x:Space n) := by
    rw [nominal_head,Submodule.starProjection_eq_self_iff.mpr x.property]; module
  rcases nominal_spectrum V hw k with e|e
  · exact e
  exfalso
  have poss := nominal_pos V (hb.trans hg.le) hb
  have orth (i : Fin n) : ⟪w i,(x:Space n)⟫=0 := by
    by_cases hi : i<k
    · exact congrFun (show f x=0 from hx) ⟨i,hi⟩
    have le := hw.2.1 (le_of_not_gt hi)
    have inner := poss.inner_left_eq_inner_right (w i) (x:Space n)
    rw [hw.2.2,eqx,real_inner_smul_left,real_inner_smul_right] at inner
    exact (mul_eq_zero.mp (show (a-c i)*⟪w i,(x:Space n)⟫=0 by linarith)).resolve_left (by linarith)
  have nrm := frame_parseval hw.1 (x:Space n)
  simp [orth] at nrm
  exact nz (Subtype.ext (norm_eq_zero.mp (by nlinarith only [nrm] : ‖(x:Space n)‖=0)))

end Paper.TwoLevel
