import Paper.MomentTrace
import Paper.BudgetSeparation

/-! Attained positive-noise semidefinite duality for general square budgets. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice Target
open scoped RealInnerProductSpace
variable {n s : ℕ} {G F : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def fullMoment (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (p : FeatureCoefficients s) :
    Endom n →ₗ[ℝ] ℝ :=
  p.1 • traceVal + p.2.1 • gramTrace O + ∑ i, p.2.2 i • (LinearMap.proj i).comp (squareMoment J)

theorem fullMoment_apply (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (p : FeatureCoefficients s)
    (V : Endom n) : fullMoment J O p V =
    p.1*traceVal V+p.2.1*gramTrace O V+∑ i, p.2.2 i*squareMoment J V i := by
  simp [fullMoment,LinearMap.sum_apply]

theorem fullMoment_rankOne (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (p : FeatureCoefficients s) (x : Space n) :
    fullMoment J O p (InnerProductSpace.rankOne ℝ x x) = ⟪x,featureOperator J O p x⟫ := by
  simp [fullMoment_apply,featureOperator_form,traceVal_rankOne,gramTrace_rankOne,squareMoment_rankOne]

def dualFeasible (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    (p : FeatureCoefficients s) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ (∀ i, 0 ≤ p.2.2 i) ∧ (featureOperator J O p-T.adjoint.comp T).IsPositive

def dualValue (B : Set (Fin s → ℝ)) (M ε : ℝ) (p : FeatureCoefficients s) :=
  M^2*p.1 + featureSupport B p.2.2 + p.2.1*ε^2

theorem dual_iff_moment (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (T : Space n →L[ℝ] G) (p : FeatureCoefficients s) (hl : 0 ≤ p.1) (hm : 0 ≤ p.2.1)
    (hw : ∀ i, 0 ≤ p.2.2 i) :
    (featureOperator J O p-T.adjoint.comp T).IsPositive ↔
      ∀ V : Endom n, V.IsPositive → gramTrace T V ≤ fullMoment J O p V := by
  have diag : (Sylvester.diagonal (EuclideanSpace.basisFun (Fin s) ℝ) p.2.2).IsPositive :=
    ContinuousLinearMap.isPositive_sum _ (fun i _ =>
      (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (hw i))
  have pos : (featureOperator J O p).IsPositive :=
    ((ContinuousLinearMap.isPositive_id.smul_of_nonneg hl).add (diag.adjoint_conj J)).add
      (O.isPositive_adjoint_comp_self.smul_of_nonneg hm)
  constructor
  · intro hd V hV
    apply sub_nonneg.mp
    apply rankOne_test (f := fullMoment J O p - gramTrace T) _ V hV
    intro x
    change 0 ≤ fullMoment J O p _ - gramTrace T _
    rw [fullMoment_rankOne,gramTrace_rankOne]
    have ev := hd.inner_nonneg_right x
    change 0 ≤ ⟪x,featureOperator J O p x-T.adjoint (T x)⟫ at ev
    rwa [inner_sub_right,T.adjoint_inner_right,real_inner_self_eq_norm_sq] at ev
  · intro h
    refine ⟨pos.isSymmetric.sub T.isPositive_adjoint_comp_self.isSymmetric,fun x => ?_⟩
    change 0 ≤ ⟪featureOperator J O p x - T.adjoint (T x),x⟫
    rw [inner_sub_left,T.adjoint_inner_left,real_inner_self_eq_norm_sq,
      show ⟪featureOperator J O p x,x⟫ = ⟪x,featureOperator J O p x⟫ from real_inner_comm _ _]
    have hh := h _ (InnerProductSpace.isPositive_rankOne_self x)
    rwa [fullMoment_rankOne,gramTrace_rankOne,← sub_nonneg] at hh

theorem weak_duality (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (T : Space n →L[ℝ] G) {B : Set (Fin s → ℝ)} (hc : IsCompact B) {M ε : ℝ} {V : Endom n}
    (hV : V ∈ primalSet J O B M ε) {p : FeatureCoefficients s} (hd : dualFeasible J O T p) :
    gramTrace T V ≤ dualValue B M ε p := by
  obtain ⟨hV,htr,ho,hb⟩ := hV
  obtain ⟨hl,hm,hw,hd⟩ := hd
  have ht := (dual_iff_moment J O T p hl hm hw).mp hd V hV
  rw [fullMoment_apply] at ht
  have hcost := (featureBudget_le_iff hc ⟨_,hb⟩ p M ε (dualValue B M ε p)).mpr le_rfl _ hb
  unfold featureBudget at hcost
  linarith only [ht,hcost,mul_le_mul_of_nonneg_left htr hl,mul_le_mul_of_nonneg_left ho hm]

private abbrev Ix (s : ℕ) := Option (Option (Fin s))

private def pack (x y : ℝ) (v : Fin s → ℝ) : Ix s → ℝ
  | none => x
  | some none => y
  | some (some i) => v i

private theorem pack_sum (w : Ix s → ℝ) (x y : ℝ) (v : Fin s → ℝ) :
    ∑ i, w i*pack x y v i = w none*x + w (some none)*y + ∑ i, w (some (some i))*v i := by
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [pack]; ring

private def measurements (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) :
    Endom n →ₗ[ℝ] Ix s → ℝ :=
  LinearMap.pi fun
    | none => traceVal
    | some none => gramTrace O
    | some (some i) => (LinearMap.proj i).comp (squareMoment J)

private theorem pack_convex {B : Set (Fin s → ℝ)} (hc : Convex ℝ B) (x y : ℝ) :
    Convex ℝ (pack x y '' B) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ t u ht hu htu
  refine ⟨_,hc ha hb ht hu htu,?_⟩
  funext i
  cases i with
  | none => change x=t*x+u*x; nlinarith only [congrArg (fun z : ℝ => z*x) htu]
  | some i =>
    cases i with
    | none => change y=t*y+u*y; nlinarith only [congrArg (fun z : ℝ => z*y) htu]
    | some i => rfl

/-- Positive-noise strong duality for the original trace-constrained moment SDP.
Both the primal maximizer and the dual minimizing coefficient triple are attained. -/
theorem strong_duality (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G)
    {B : Set (Fin s → ℝ)} (hc : IsCompact B) (hv : Convex ℝ B) {b₀ : Fin s → ℝ}
    (hb₀ : b₀ ∈ B) (hpos : ∀ i, 0 < b₀ i)
    (down : ∀ b ∈ B, ∀ u : Fin s → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ b i) → u ∈ B)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ V ∈ primalSet J O B M ε, ∃ p : FeatureCoefficients s, dualFeasible J O T p ∧
      IsGreatest (gramTrace T '' primalSet J O B M ε) (gramTrace T V) ∧
      IsLeast (dualValue B M ε '' {p | dualFeasible J O T p}) (gramTrace T V) ∧
      dualValue B M ε p = gramTrace T V := by
  classical
  let K := primalSet J O B M ε
  have zB : 0 ∈ B := down b₀ hb₀ 0 (fun i => ⟨le_rfl,(hpos i).le⟩)
  have zK : (0 : Endom n) ∈ K :=
    ⟨ContinuousLinearMap.isPositive_zero,by simp [sq_nonneg],by simp [sq_nonneg],by simpa using zB⟩
  obtain ⟨V,hV,maxV⟩ := (primalSet_compact J O hc.isClosed M ε).exists_isMaxOn ⟨0,zK⟩
    (gramTrace T).continuous_of_finiteDimensional.continuousOn
  let m := gramTrace T V
  let f := measurements J O
  let D := pack (s := s) (M^2) (ε^2) '' B
  have good (l : Ix s) : 0 < pack (M^2) (ε^2) b₀ l := by
    cases l with
    | none => exact sq_pos_of_pos hM
    | some l => cases l with
      | none => exact sq_pos_of_pos hε
      | some i => exact hpos i
  obtain ⟨w,hw,dom,cost⟩ := budget_multipliers (P := {V : Endom n | V.IsPositive}) psd_convex
    ContinuousLinearMap.isPositive_zero (fun _ ht _ hx => hx.smul_of_nonneg ht)
    (B := D) (pack_convex hv _ _) ⟨b₀,hb₀,rfl⟩ good f (gramTrace T) m (gramTrace_nonneg T hV.1) (by
      rintro Z hZ _ ⟨b,hb,rfl⟩ eligible
      exact maxV ⟨hZ,eligible none,eligible (some none),
        down b hb _ (fun i => ⟨squareMoment_nonneg J hZ i,eligible (some (some i))⟩)⟩)
  let p : FeatureCoefficients s := (w none,w (some none),fun i => w (some (some i)))
  have hd : dualFeasible J O T p := by
    refine ⟨hw _,hw _,fun _ => hw _,(dual_iff_moment J O T p (hw _) (hw _) (fun _ => hw _)).mpr ?_⟩
    intro Z hZ
    have h := dom Z hZ
    have fm : f Z = pack (traceVal Z) (gramTrace O Z) (squareMoment J Z) := by
      funext i; cases i with | none => rfl | some i => cases i <;> rfl
    rw [fm,pack_sum] at h
    simpa [fullMoment_apply,p] using h
  have cstrong : dualValue B M ε p ≤ m := by
    apply (featureBudget_le_iff hc ⟨b₀,hb₀⟩ p M ε m).mp
    intro b hb
    have h := cost _ ⟨b,hb,rfl⟩
    simpa [featureBudget,p,pack,add_assoc] using h
  have eq := cstrong.antisymm (weak_duality J O T hc hV hd)
  refine ⟨V,hV,p,hd,⟨⟨V,hV,rfl⟩,?_⟩,⟨⟨p,hd,eq⟩,?_⟩,eq⟩
  · rintro _ ⟨Z,hZ,rfl⟩
    exact maxV hZ
  · rintro _ ⟨q,hq,rfl⟩
    exact weak_duality J O T hc hV hq
end Paper.Moment

