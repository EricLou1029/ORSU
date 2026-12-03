import Paper.Plateau
import Mathlib.Analysis.Normed.Module.Ball.Action

/-! The observation dimension in Proposition 3.4, reduced to the classical
Euclidean Borsuk–Ulam theorem. Its closed application is in the topology project. -/
noncomputable section
namespace Paper.PlateauTopology
open Set ScalarPrice Metric
variable {n m : ℕ}

abbrev Sphere (d : ℕ) := ↥(sphere (0 : Space (d+1)) 1)

/-- Noiseless full-state risk for a continuous observation defined only on K. -/
def error {K : Set (Space n)} (φ : C(K,Space m)) : ℝ :=
  sInf {b | 0≤b ∧ ∃ f : Space m → Space n, Measurable f ∧ ∀ x : K, ‖f (φ x)-x.val‖≤b}

private theorem pad (h : m≤n) : ∃ f : Space m → Space n, Continuous f ∧ Function.Injective f := by
  classical
  let F (x : Space m) := WithLp.toLp 2 (fun i : Fin n => if hi : i.val<m then x ⟨i,hi⟩ else (0:ℝ))
  refine ⟨F,?_,?_⟩
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro i
    by_cases hi : i.val<m
    · simpa [hi] using (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) ⟨i,hi⟩)
    · simpa [hi] using (continuous_const : Continuous (fun _ : Space m => (0:ℝ)))
  · intro x y eq
    ext i
    have e := congrArg (fun z : Space n => z ⟨i.val,i.isLt.trans_le h⟩) eq
    simpa [F,i.isLt] using e

theorem observation_count
    (bu : ∀ d, ∀ f : C(Sphere d, Space d), ∃ x : Sphere d, f x=f (-x))
    {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ} (hA : A.IsPositive)
    (hf : OrderedFrame A v a) (k : Fin n) {δ M : ℝ} (hd : 0≤δ) (hM : 0<M) :
    let K := covarianceClass A k δ M
    let F := plateau v a k δ
    IsLeast {m : ℕ | ∃ φ : C(K,Space m), error φ<M} (Module.finrank ℝ F) := by
  intro K F
  let e := (stdOrthonormalBasis ℝ F).repr
  constructor
  · let φ : C(K,Space (Module.finrank ℝ F)) := ⟨fun x => e ((plateauProjection F) x.val),
      e.continuous.comp ((plateauProjection F).continuous.comp continuous_subtype_val)⟩
    obtain ⟨b,bl,bp,bd⟩ := plateau_projection_gain hA hf k hd hM
    refine ⟨φ,lt_of_le_of_lt (csInf_le (show BddBelow {b | 0≤b ∧ ∃ f : Space _ → Space n,
      Measurable f ∧ ∀ x : K, ‖f (φ x)-x.val‖≤b} from ⟨0,fun _ h => h.1⟩) ?_) bl⟩
    refine ⟨bp, fun z => (e.symm z : Space n), (continuous_subtype_val.comp e.symm.continuous).measurable,?_⟩
    intro x
    simpa [φ] using bd x.val x.property 0 (by simp)
  · rintro m ⟨φ,gain⟩
    by_contra! low
    obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank ℝ F≠0 by omega)
    have count : m≤d := by omega
    let b := (stdOrthonormalBasis ℝ F).reindex (finCongr eq)
    let V (x : Sphere d) : F := M • b.repr.symm x.val
    have size (x : Sphere d) : ‖(V x : Space n)‖=M := by
      have h : ‖x.val‖=1 := by simpa using x.property
      change ‖M • b.repr.symm x.val‖=M
      rw [norm_smul,b.repr.symm.norm_map,h,Real.norm_eq_abs,abs_of_pos hM,mul_one]
    let j (x : Sphere d) : K := ⟨V x, plateau_ball_subset hA hf k hd (size x).le (V x).property⟩
    obtain ⟨I,cont,inj⟩ := pad count
    have cj : Continuous j := by
      apply Continuous.subtype_mk
      apply continuous_subtype_val.comp
      exact (b.repr.symm.continuous.comp (continuous_subtype_val : Continuous (Subtype.val : Sphere d → _))).const_smul M
    obtain ⟨x,ex⟩ := bu d ⟨fun s => I (φ (j s)),cont.comp (φ.continuous.comp cj)⟩
    have same : φ (j x)=φ (j (-x)) := inj ex
    have neg : (j (-x)).val = -(j x).val := by change ((M • b.repr.symm (-x.val) : F) : Space n)=_; simp [j,V]
    have lower : M≤error φ := by
      apply le_csInf (s:={b | 0≤b ∧ ∃ f : Space m → Space n, Measurable f ∧ ∀ z : K, ‖f (φ z)-z.val‖≤b})
      · exact ⟨M,hM.le,fun _ => 0,measurable_const,fun z => by simpa using z.property.1⟩
      · rintro r ⟨_,f,_,bound⟩
        have h₁ := bound (j x)
        have h₂ := bound (j (-x))
        rw [←same,neg] at h₂
        have q := norm_sub_le_norm_sub_add_norm_sub (j x).val (f (φ (j x))) (-(j x).val)
        rw [norm_sub_rev (j x).val (f _),sub_neg_eq_add,←two_smul ℝ,norm_smul,Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0:ℝ)<2),size] at q
        linarith
    exact (not_lt_of_ge lower) gain
end Paper.PlateauTopology
