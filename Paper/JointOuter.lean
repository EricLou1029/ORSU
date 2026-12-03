import Paper.JointOuterNominal
import Paper.JointOuterSDP
import Paper.JointOuterRisk

/-! Corollary 6.4 and the existential statement of Theorem 7.1. -/
noncomputable section
namespace Paper.JointOuter
open Set Matrix ScalarPrice PaperGeometry
open scoped Pointwise RealInnerProductSpace ENNReal
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ} {δ M : ℝ}

/-- An explicit finite semidefinite representation in the chosen nominal
eigenframe. The ball and both tail constraints are affine symmetric matrices. -/
def spectralSDP (C : Set (Space n)) (v : Fin n → Space n) (hv : Orthonormal ℝ v)
    (a : Fin n → ℝ) (k : Fin n) (δ M : ℝ) : Prop :=
  ∃ r s : ℕ, ∃ idx : Fin r ⊕ Fin s ≃ Fin n,
    (∀ i, a k ≤ a (idx (.inl i))) ∧ (∀ j, a (idx (.inr j)) < a k) ∧
    ∀ x, x∈C ↔ (ballBlock x M).PosSemidef ∧
      uniformTailBlocks (gapMatrix (fun i => a (idx (.inl i))) (fun j => a (idx (.inr j))))
        (2*δ) M ((frameSplit hv idx x).snd).ofLp

def nominalSolid (C : Set (Space n)) (v : Fin n → Space n) : Prop :=
  ∀ x∈C, ∀ y : Space n, (∀ i, |⟪v i,y⟫|≤|⟪v i,x⟫|) → y∈C

/-- The explicit joint outer body, for the same original covariance state
class in both inclusions, at every nonnegative radius and amplitude. -/
theorem exists_joint_outer (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (hd : 0≤δ) (hm : 0≤M) :
    let K := covarianceClass A k δ M
    ∃ C : Set (Space n), spectralSDP C v hf.1 a k δ M ∧ IsCompact C ∧ Convex ℝ C ∧
      nominalSolid C v ∧ Convex ℝ (nominalSquares v '' C) ∧ convexHull ℝ K ⊆ C ∧
        ∀ x∈C, (3:ℝ)⁻¹ • x∈halfDiff K := by
  obtain ⟨r,s,idx,hhead,htail⟩ := exists_head_tail_indices a k
  let e := frameSplit hf.1 idx
  let h := fun i : Fin r => a (idx (.inl i))
  let l := fun j : Fin s => a (idx (.inr j))
  let C := opBody e (coordDiag h) (coordDiag l) δ M
  obtain ⟨outer,inner⟩ := frameSplit_sandwich hA hf k idx hhead htail (δ:=δ) (M:=M)
  obtain ⟨compact,convex⟩ := opBody_compact_convex e h l hd hm
  exact ⟨C,⟨r,s,idx,hhead,htail,opBody_finite_sdp e h l hd hm⟩,compact,convex,
    opBody_nominal_solid hf.1 idx h l hd hm,opBody_nominal_square_convex hf.1 idx h l hd hm,
    convexHull_min outer convex,inner⟩

/-- Corollary 6.4: finite SDP geometry, both scalar error bounds,
the factor-three price, and a maximizing point with an original noisy witness. -/
theorem joint_outer_scalar (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (hd : 0≤δ) (hm : 0≤M) :
    let K := covarianceClass A k δ M
    ∃ C : Set (Space n), spectralSDP C v hf.1 a k δ M ∧ IsCompact C ∧ Convex ℝ C ∧
      nominalSolid C v ∧ Convex ℝ (nominalSquares v '' C) ∧ convexHull ℝ K ⊆ C ∧
      C ⊆ (3:ℝ) • halfDiff K ∧ dilationPrice K≤3 ∧ allPrice K≤3 ∧
      ∀ (m : ℕ) (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] ℝ) (ε : ℝ), 0≤ε →
      linearRisk K O T ε ≤ linearRisk C O T ε ∧ linearRisk C O T ε ≤ 3*risk K O T (ε/3) ∧
      ambiguity C O T (3*ε)/3 ≤ risk K O T ε ∧ risk K O T ε ≤ ambiguity C O T ε ∧
      ∃ x∈C, ‖O x‖≤3*ε ∧ T x=ambiguity C O T (3*ε) ∧
        ∃ p∈K, ∃ q∈K, (3:ℝ)⁻¹ • x=(2:ℝ)⁻¹ • (p-q) ∧
          ∃ e₁ e₂ : Space m, ‖e₁‖≤ε ∧ ‖e₂‖≤ε ∧ O p+e₁=O q+e₂ := by
  obtain ⟨C,sdp,hc,cc,solid,sq,outer,inner⟩ := exists_joint_outer hA hf k hd hm
  let K := covarianceClass A k δ M
  have nk : K.Nonempty := ⟨0,zero_mem_covarianceClass hA hd hm⟩
  have prices := joint_price_three covarianceClass_compact nk (fun _ => covarianceClass_neg)
    covarianceClass_star outer inner
  have sc (x : Space n) (hx : x∈C) : -x∈C := solid x hx _ (by simp)
  exact ⟨C,sdp,hc,cc,solid,sq,outer,fun x hx => (mem_smul_set_iff_inv_smul_mem₀
    (by norm_num : (3:ℝ)≠0) _ x).mpr (inner x hx),prices.2,prices.1,
    fun _ O T _ he => joint_scalar_comparison covarianceClass_compact nk (fun _ => covarianceClass_neg)
      hc cc sc outer inner O T he⟩

/-- Theorem 7.1. The joint certificate also satisfies the vector
outer-body existence claim, since its half-difference factor is three. -/
theorem joint_outer_vector (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (hd : 0≤δ) (hm : 0≤M) :
    let K := covarianceClass A k δ M
    ∃ C : Set (Space n), spectralSDP C v hf.1 a k δ M ∧ IsCompact C ∧ Convex ℝ C ∧
      nominalSolid C v ∧ Convex ℝ (nominalSquares v '' C) ∧ convexHull ℝ K ⊆ C ∧
      C ⊆ (2*Real.sqrt 5) • halfDiff K ∧ C ⊆ (3:ℝ) • convexHull ℝ K := by
  obtain ⟨C,sdp,hc,cc,solid,sq,outer,inner⟩ := exists_joint_outer hA hf k hd hm
  refine ⟨C,sdp,hc,cc,solid,sq,outer,?_,?_⟩
  · intro x hx
    let b := 2*Real.sqrt 5
    have pos : 0<b := by dsimp [b]; positivity
    have hb : 3≤b := by dsimp [b]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5),Real.sqrt_nonneg 5]
    apply (mem_smul_set_iff_inv_smul_mem₀ pos.ne' _ _).mpr
    have he := (halfDiff_star covarianceClass_star).smul_mem (inner x hx) (by positivity : 0≤3/b)
      ((div_le_one pos).mpr hb)
    simpa only [smul_smul,show (3/b)*(3:ℝ)⁻¹=b⁻¹ by ring] using he
  · intro x hx
    exact (mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (3:ℝ)≠0) _ x).mpr
      (halfDiff_subset_hull (fun _ => covarianceClass_neg) (inner x hx))

end Paper.JointOuter
