import Paper.FeatureSelection
import Paper.WeightedSylvester

/-! The normalized coefficient family in (upper:feature-selection-value). -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n s : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

abbrev FeatureCoefficients (s : ℕ) := ℝ × ℝ × (Fin s → ℝ)

def featureBudget (M ε : ℝ) (p : FeatureCoefficients s) (b : Fin s → ℝ) : ℝ :=
  p.1*M^2 + p.2.1*ε^2 + ∑ i, p.2.2 i*b i

def normalizedCoefficients (B : Set (Fin s → ℝ)) (M ε : ℝ) : Set (FeatureCoefficients s) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ (∀ i, 0 ≤ p.2.2 i) ∧ ∀ b ∈ B, featureBudget M ε p b ≤ 1}

def featureOperator (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (p : FeatureCoefficients s) : Endom n :=
  p.1 • ContinuousLinearMap.id ℝ (Space n) +
    J.adjoint.comp ((Sylvester.diagonal (EuclideanSpace.basisFun (Fin s) ℝ) p.2.2).comp J) +
    p.2.1 • O.adjoint.comp O

def featureFamily (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (B : Set (Fin s → ℝ)) (M ε : ℝ) : Set (Endom n) :=
  featureOperator J O '' normalizedCoefficients B M ε

private theorem closed_all {X : Type*} [TopologicalSpace X] {I : Sort*} {p : X → I → Prop}
    (hp : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  simpa only [ofPred_forall] using isClosed_iInter hp

theorem featureFamily_compact (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {B : Set (Fin s → ℝ)} {b : Fin s → ℝ} (hb : b ∈ B) (hp : ∀ i, 0 < b i)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) : IsCompact (featureFamily J O B M ε) := by
  classical
  have closed : IsClosed (normalizedCoefficients B M ε) := by
    have hl : IsClosed {p : FeatureCoefficients s | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
    have hm : IsClosed {p : FeatureCoefficients s | 0 ≤ p.2.1} := isClosed_le continuous_const (by fun_prop)
    have hw : IsClosed {p : FeatureCoefficients s | ∀ i, 0 ≤ p.2.2 i} :=
      closed_all (fun i => isClosed_le continuous_const (by fun_prop))
    have hb' : IsClosed {p : FeatureCoefficients s | ∀ b ∈ B, featureBudget M ε p b ≤ 1} := by
      apply closed_all
      intro b
      apply closed_all
      intro _
      apply isClosed_le _ continuous_const
      unfold featureBudget
      fun_prop
    exact hl.inter (hm.inter (hw.inter hb'))
  let box : Set (FeatureCoefficients s) := Icc 0 ((M^2)⁻¹) ×ˢ
    (Icc 0 ((ε^2)⁻¹) ×ˢ univ.pi (fun i => Icc 0 (b i)⁻¹))
  have cp : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  have sub : normalizedCoefficients B M ε ⊆ box := by
    intro p h
    obtain ⟨hl,hm,hw,hcost⟩ := h
    have hh := hcost b hb
    unfold featureBudget at hh
    have nn i : 0 ≤ p.2.2 i*b i := mul_nonneg (hw i) (hp i).le
    have ns := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nn i)
    have nl := mul_nonneg hl (sq_nonneg M)
    have nm := mul_nonneg hm (sq_nonneg ε)
    refine ⟨⟨hl,?_⟩,⟨hm,?_⟩,fun i _ => ⟨hw i,?_⟩⟩
    · rw [← one_div,le_div_iff₀ (sq_pos_of_pos hM)]; linarith
    · rw [← one_div,le_div_iff₀ (sq_pos_of_pos hε)]; linarith
    · have he := Finset.single_le_sum (s := Finset.univ) (f := fun i => p.2.2 i*b i)
          (fun i _ => nn i) (Finset.mem_univ i)
      rw [← one_div,le_div_iff₀ (hp i)]; linarith
  apply (cp.of_isClosed_subset closed sub).image
  unfold featureOperator Sylvester.diagonal
  fun_prop

theorem featureFamily_positive (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (B : Set (Fin s → ℝ)) (M ε : ℝ) : ∀ Q ∈ featureFamily J O B M ε, Q.IsPositive := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hl,hm,hw,_⟩ := hp
  have diag : (Sylvester.diagonal (EuclideanSpace.basisFun (Fin s) ℝ) p.2.2).IsPositive :=
    ContinuousLinearMap.isPositive_sum _ (fun i _ =>
      (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (hw i))
  exact ((ContinuousLinearMap.isPositive_id.smul_of_nonneg hl).add (diag.adjoint_conj J)).add
    (O.isPositive_adjoint_comp_self.smul_of_nonneg hm)

theorem featureFamily_contains_id (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (B : Set (Fin s → ℝ)) {M ε : ℝ} (hM : 0 < M) :
    (M^2)⁻¹ • ContinuousLinearMap.id ℝ (Space n) ∈ featureFamily J O B M ε := by
  let p : FeatureCoefficients s := ((M^2)⁻¹,0,0)
  refine ⟨p,⟨by dsimp [p]; positivity,le_rfl,fun _ => le_rfl,fun b _ => ?_⟩,?_⟩
  · simp [featureBudget,p,hM.ne']
  · apply ContinuousLinearMap.ext
    intro x
    simp [p,featureOperator,Sylvester.diagonal]

/-- Costed dual feasibility in (upper:dual). The support term is written as
the equivalent family of inequalities for every possible square budget. -/
def featureCosts (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (B : Set (Fin s → ℝ)) (M ε : ℝ) {q : ℕ} (U : Space q →ₗᵢ[ℝ] Space n) : Set ℝ :=
  {t | ∃ p : FeatureCoefficients s, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ (∀ i, 0 ≤ p.2.2 i) ∧
    (∀ b ∈ B, featureBudget M ε p b ≤ t) ∧
    (featureOperator J O p-U.toContinuousLinearMap.comp U.toContinuousLinearMap.adjoint).IsPositive}

private theorem featureOperator_smul (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (t : ℝ) (p : FeatureCoefficients s) :
    featureOperator J O (t • p) = t • featureOperator J O p := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [featureOperator,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,Sylvester.diagonal,sum_apply,Pi.smul_apply,
    mul_smul,smul_add,Finset.smul_sum,map_sum,map_smul]

private theorem featureBudget_smul (M ε t : ℝ) (p : FeatureCoefficients s) (b : Fin s → ℝ) :
    featureBudget M ε (t • p) b = t*featureBudget M ε p b := by
  simp only [featureBudget,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    mul_add,Finset.mul_sum,mul_assoc]

theorem featureCosts_eq (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {B : Set (Fin s → ℝ)} {b : Fin s → ℝ} (hb : b ∈ B) (hp : ∀ i, 0 < b i)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (k : Fin n) (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) :
    featureCosts J O B M ε U = familyCosts (featureFamily J O B M ε) U := by
  ext t
  constructor
  · rintro ⟨p,hl,hm,hw,hcost,hd⟩
    have hh := hcost b hb
    have nn i : 0 ≤ p.2.2 i*b i := mul_nonneg (hw i) (hp i).le
    have ns := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nn i)
    have nl := mul_nonneg hl (sq_nonneg M)
    have nm := mul_nonneg hm (sq_nonneg ε)
    unfold featureBudget at hh
    have ht : 0 ≤ t := by linarith
    have htp : 0 < t := by
      by_contra! bad
      have zl : p.1 = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith : p.1*M^2 ≤ 0) (sq_pos_of_pos hM)) hl
      have zm : p.2.1 = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith : p.2.1*ε^2 ≤ 0) (sq_pos_of_pos hε)) hm
      have zw (i) : p.2.2 i = 0 := by
        have he := Finset.single_le_sum (s := Finset.univ) (f := fun i => p.2.2 i*b i)
          (fun i _ => nn i) (Finset.mem_univ i)
        exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith : p.2.2 i*b i ≤ 0) (hp i)) (hw i)
      have zero : featureOperator J O p = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        simp [featureOperator,zl,zm,Sylvester.diagonal,zw]
      rw [zero] at hd
      have hf : OrderedFrame (0 : Endom n) (EuclideanSpace.basisFun (Fin n) ℝ) (fun _ => 0) :=
        ⟨(EuclideanSpace.basisFun _ ℝ).orthonormal,antitone_const,fun _ => by simp⟩
      have := cutoff_of_dominates hf k U hd
      norm_num at this
    let u := t⁻¹ • p
    have hu : u ∈ normalizedCoefficients B M ε := by
      refine ⟨mul_nonneg (inv_nonneg.mpr ht) hl,mul_nonneg (inv_nonneg.mpr ht) hm,
        fun i => mul_nonneg (inv_nonneg.mpr ht) (hw i),fun z hz => ?_⟩
      rw [show featureBudget M ε u z = t⁻¹*featureBudget M ε p z from featureBudget_smul ..,
        ← div_eq_inv_mul,div_le_one htp]
      exact hcost z hz
    refine ⟨ht,_,⟨u,hu,rfl⟩,?_⟩
    rwa [show featureOperator J O u = t⁻¹ • featureOperator J O p from featureOperator_smul ..,
      smul_smul,mul_inv_cancel₀ htp.ne',one_smul]
  · rintro ⟨ht,_,⟨p,⟨hl,hm,hw,hcost⟩,rfl⟩,hd⟩
    refine ⟨t • p,mul_nonneg ht hl,mul_nonneg ht hm,fun i => mul_nonneg ht (hw i),fun z hz => ?_,?_⟩
    · rw [featureBudget_smul]
      simpa using mul_le_mul_of_nonneg_left (hcost z hz) ht
    · rwa [featureOperator_smul]

/-- Support function of the square-budget set. -/
def featureSupport (B : Set (Fin s → ℝ)) (w : Fin s → ℝ) : ℝ :=
  sSup ((fun b => ∑ i, w i*b i) '' B)

theorem featureBudget_le_iff {B : Set (Fin s → ℝ)} (hc : IsCompact B) (hn : B.Nonempty)
    (p : FeatureCoefficients s) (M ε t : ℝ) :
    (∀ b ∈ B, featureBudget M ε p b ≤ t) ↔
      M^2*p.1+featureSupport B p.2.2+p.2.1*ε^2 ≤ t := by
  let f := fun b : Fin s → ℝ => ∑ i, p.2.2 i*b i
  have cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨b,hb,hm⟩ := hc.exists_isMaxOn hn cont.continuousOn
  have sup : featureSupport B p.2.2 = f b := IsGreatest.csSup_eq
    ⟨⟨b,hb,rfl⟩,fun _ ⟨z,hz,he⟩ => he ▸ hm hz⟩
  rw [sup]
  constructor
  · intro hall
    have h := hall b hb
    change p.1*M^2+p.2.1*ε^2+f b ≤ t at h
    linarith
  · intro h z hz
    change p.1*M^2+p.2.1*ε^2+f z ≤ t
    have maxz : f z ≤ f b := hm hz
    linarith only [h,maxz]

def featureDualOpt (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    (B : Set (Fin s → ℝ)) (M ε : ℝ) {q : ℕ} (U : Space q →ₗᵢ[ℝ] Space n) : ℝ :=
  sInf {t | ∃ p : FeatureCoefficients s, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ (∀ i, 0 ≤ p.2.2 i) ∧
    M^2*p.1+featureSupport B p.2.2+p.2.1*ε^2 ≤ t ∧
    (featureOperator J O p-U.toContinuousLinearMap.comp U.toContinuousLinearMap.adjoint).IsPositive}

theorem feature_selection_value (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {B : Set (Fin s → ℝ)} (hc : IsCompact B) {b : Fin s → ℝ} (hb : b ∈ B) (hp : ∀ i, 0 < b i)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (k : Fin n) :
    let Q := featureFamily J O B M ε
    let eig := familyEigenvalue Q (featureFamily_positive J O B M ε) k
    ∃ H : Q, (∀ A : Q, eig A ≤ eig H) ∧ 0 < eig H ∧
      ∀ (v : Fin n → Space n) (fr : OrderedFrame H.val v (fun j =>
          familyEigenvalue Q (featureFamily_positive J O B M ε) j H)),
        featureDualOpt J O B M ε (leadingColumns fr.1 k) = (eig H)⁻¹ ∧
          IsLeast (Set.range (fun U : Space (k.val+1) →ₗᵢ[ℝ] Space n => featureDualOpt J O B M ε U))
            (eig H)⁻¹ := by
  intro Q eig
  have eq (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) : featureDualOpt J O B M ε U = sInf (familyCosts Q U) := by
    rw [← featureCosts_eq J O hb hp hM hε k U]
    unfold featureDualOpt featureCosts
    simp only [featureBudget_le_iff hc ⟨b,hb⟩]
  obtain ⟨H,hm,hp',hall⟩ := family_selection Q (featureFamily_compact J O hb hp hM hε)
    (featureFamily_positive _ _ _ _ _) (inv_pos.mpr (sq_pos_of_pos hM))
    (featureFamily_contains_id J O B hM) k
  exact ⟨H,hm,hp',fun v fr => by simpa only [eq] using hall v fr⟩


/-- Coordinate squares of a solid body, equivalently the square-root definition in §10. -/
def coordinateSquares (S : Set (Space s)) : Set (Fin s → ℝ) :=
  (fun x : Space s => fun i => (x i)^2) '' S

theorem coordinateSquares_compact {S : Set (Space s)} (hc : IsCompact S) :
    IsCompact (coordinateSquares S) := hc.image (by fun_prop)

theorem coordinateSquares_sqrt {S : Set (Space s)}
    (solid : ∀ x ∈ S, ∀ y : Space s, (∀ i, |y i| ≤ |x i|) → y ∈ S) (b : Fin s → ℝ) :
    b ∈ coordinateSquares S ↔ (∀ i, 0 ≤ b i) ∧ WithLp.toLp 2 (fun i => Real.sqrt (b i)) ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨fun i => sq_nonneg _,solid x hx _ (fun i => ?_)⟩
    change |Real.sqrt ((x i)^2)| ≤ |x i|
    rw [Real.sqrt_sq_eq_abs,abs_abs]
  · rintro ⟨hn,hm⟩
    refine ⟨_,hm,funext (fun i => Real.sq_sqrt (hn i))⟩

theorem square_interior_positive {S : Set (Space s)} (hc : Convex ℝ S)
    (hs : ∀ x ∈ S, -x ∈ S) (hn : (interior S).Nonempty) :
    ∃ b ∈ coordinateSquares S, ∀ i, 0 < b i := by
  obtain ⟨x,hx⟩ := hn
  have inc : (fun x : Space s => -x) ⁻¹' S ⊆ S := fun x h => by simpa using hs (-x) h
  have hneg : -x ∈ interior S := interior_mono inc
    (preimage_interior_subset_interior_preimage continuous_neg (show -(-x) ∈ interior S by simpa))
  have hzero : (0 : Space s) ∈ interior S := by
    have hm := hc.interior hx hneg (a := (2:ℝ)⁻¹) (b := (2:ℝ)⁻¹)
      (by positivity) (by positivity) (by norm_num)
    simpa using hm
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  let u : Space s := WithLp.toLp 2 (fun _ => (1:ℝ))
  let t := r/(1+‖u‖)
  have ht : 0 < t := div_pos hr (by positivity)
  have ht' : t*(1+‖u‖) = r := div_mul_cancel₀ _ (by positivity)
  have mem : t • u ∈ S := hball (by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    nlinarith only [ht,ht'])
  refine ⟨_,⟨t • u,mem,rfl⟩,fun i => ?_⟩
  change 0 < (t*1)^2
  simpa using sq_pos_of_pos ht

/-- The feature-selection identity for the square budget of the original prior. -/
theorem square_budget_selection (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] F)
    {S : Set (Space s)} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hsym : ∀ x ∈ S, -x ∈ S) (hne : (interior S).Nonempty)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (k : Fin n) :
    let B := coordinateSquares S
    let Q := featureFamily J O B M ε
    let eig := familyEigenvalue Q (featureFamily_positive J O B M ε) k
    IsCompact Q ∧ ∃ H : Q, (∀ A : Q, eig A ≤ eig H) ∧ 0 < eig H ∧
      ∀ (v : Fin n → Space n) (fr : OrderedFrame H.val v (fun j =>
          familyEigenvalue Q (featureFamily_positive J O B M ε) j H)),
        featureDualOpt J O B M ε (leadingColumns fr.1 k) = (eig H)⁻¹ ∧
          IsLeast (Set.range (fun U : Space (k.val+1) →ₗᵢ[ℝ] Space n => featureDualOpt J O B M ε U)) (eig H)⁻¹ := by
  obtain ⟨b,hb,hp⟩ := square_interior_positive hconv hsym hne
  exact ⟨featureFamily_compact J O hb hp hM hε,
    feature_selection_value J O (coordinateSquares_compact hS) hb hp hM hε k⟩

end Paper.Target

