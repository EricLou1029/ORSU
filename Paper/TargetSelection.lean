import Paper.SpectralChoice
import Paper.Ellipsoid

/-! Selection of a target subspace at positive noise, Theorem 3.5. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def pencil (W : Endom n) (O : Space n →L[ℝ] F) (R ε θ : ℝ) : Endom n :=
  (θ/R^2) • W + ((1-θ)/ε^2) • (O.adjoint.comp O)

theorem pencil_symmetric (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive) (R ε θ : ℝ) :
    (pencil W O R ε θ).IsSymmetric :=
  (hW.isSymmetric.smul (c := θ/R^2) rfl).add
    (O.isPositive_adjoint_comp_self.isSymmetric.smul (c := (1-θ)/ε^2) rfl)

theorem pencil_positive (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive) (R ε : ℝ)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) : (pencil W O R ε θ).IsPositive :=
  (hW.smul_of_nonneg (div_nonneg hθ.1 (sq_nonneg _))).add
    (O.isPositive_adjoint_comp_self.smul_of_nonneg (div_nonneg (sub_nonneg.mpr hθ.2) (sq_nonneg _)))

def eigenvalue (H : Endom n) (hH : H.IsSymmetric) (k : Fin n) : ℝ :=
  hH.eigenvalues finrank_euclideanSpace_fin k

theorem canonical_frame (H : Endom n) (hH : H.IsSymmetric) :
    OrderedFrame H (hH.eigenvectorBasis finrank_euclideanSpace_fin) (eigenvalue H hH) :=
  ⟨(hH.eigenvectorBasis _).orthonormal,hH.eigenvalues_antitone _,hH.apply_eigenvectorBasis _⟩

def pencilEigenvalue (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (R ε : ℝ) (k : Fin n) (θ : ℝ) :=
  eigenvalue _ (pencil_symmetric W O hW R ε θ) k

theorem pencilEigenvalue_lipschitz (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (R ε : ℝ) (k : Fin n) :
    LipschitzWith ‖(R^2)⁻¹ • W - (ε^2)⁻¹ • O.adjoint.comp O‖₊ (pencilEigenvalue W O hW R ε k) := by
  let A := (R^2)⁻¹ • W - (ε^2)⁻¹ • O.adjoint.comp O
  apply LipschitzWith.of_dist_le_mul
  intro θ φ
  have he := orderedFrame_weyl (canonical_frame _ (pencil_symmetric W O hW R ε θ))
    (canonical_frame _ (pencil_symmetric W O hW R ε φ)) k
  have de : pencil W O R ε θ - pencil W O R ε φ = (θ-φ) • A := by
    dsimp [pencil,A]
    module
  rw [de,norm_smul,Real.norm_eq_abs,mul_comm] at he
  exact he

theorem pencilEigenvalue_continuous (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (R ε : ℝ) (k : Fin n) : Continuous (pencilEigenvalue W O hW R ε k) :=
  (pencilEigenvalue_lipschitz W O hW R ε k).continuous

theorem pencil_maximum (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (hpos : ∀ x : Space n, x ≠ 0 → 0 < ⟪x,W x⟫) {R : ℝ} (hR : 0 < R) (ε : ℝ) (k : Fin n) :
    ∃ θ ∈ Icc (0:ℝ) 1, IsMaxOn (pencilEigenvalue W O hW R ε k) (Icc 0 1) θ ∧
      0 < pencilEigenvalue W O hW R ε k θ := by
  obtain ⟨θ,hθ,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (pencilEigenvalue_continuous W O hW R ε k).continuousOn
  have hf := canonical_frame _ (pencil_symmetric W O hW R ε 1)
  let z := (pencil_symmetric W O hW R ε 1).eigenvectorBasis finrank_euclideanSpace_fin k
  have nz : z ≠ 0 := hf.1.ne_zero k
  have hz : (pencil W O R ε 1) z = pencilEigenvalue W O hW R ε k 1 • z := hf.2.2 k
  have energy : 0 < ⟪z,pencil W O R ε 1 z⟫ := by
    simp only [pencil,sub_self,zero_div,zero_smul,add_zero,smul_apply,real_inner_smul_right]
    exact mul_pos (by positivity) (hpos z nz)
  rw [hz,real_inner_smul_right,real_inner_self_eq_norm_sq] at energy
  exact ⟨θ,hθ,hm,(pos_of_mul_pos_left energy (sq_nonneg _)).trans_le
    (hm (right_mem_Icc.mpr zero_le_one))⟩

theorem scaled_frame {H : Endom n} {v : Fin n → Space n} {d : Fin n → ℝ}
    (hf : OrderedFrame H v d) {s : ℝ} (hs : 0 ≤ s) :
    OrderedFrame (s • H) v (fun i => s*d i) :=
  ⟨hf.1,fun _ _ h => mul_le_mul_of_nonneg_left (hf.2.1 h) hs,fun i => by
    simp only [smul_apply,hf.2.2,smul_smul]⟩

private theorem dual_pencil (W : Endom n) (O : Space n →L[ℝ] F)
    {R ε a b : ℝ} (hR : 0 < R) (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let s := a*R^2+b*ε^2
    ∃ θ ∈ Icc (0:ℝ) 1, a • W + b • O.adjoint.comp O = s • pencil W O R ε θ := by
  intro s
  have hs : 0 ≤ s := add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
  by_cases hz : s = 0
  · have zaz : a = 0 := by
      have hx : a*R^2 ≤ 0 := by dsimp [s] at hz; linarith [mul_nonneg hb (sq_nonneg ε)]
      exact le_antisymm (nonpos_of_mul_nonpos_left hx (sq_pos_of_pos hR)) ha
    have zb : b = 0 := by
      have hx : b*ε^2 ≤ 0 := by dsimp [s] at hz; linarith [mul_nonneg ha (sq_nonneg R)]
      exact le_antisymm (nonpos_of_mul_nonpos_left hx (sq_pos_of_pos hε)) hb
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    rw [zaz,zb,hz]
    apply ContinuousLinearMap.ext
    intro x
    simp [smul_apply]
  have hspos := lt_of_le_of_ne hs (Ne.symm hz)
  let θ := a*R^2/s
  have hθ : θ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg ha (sq_nonneg _)) hs,
    (div_le_one hspos).mpr (le_add_of_nonneg_right (mul_nonneg hb (sq_nonneg ε)))⟩
  have ea : s*(θ/R^2) = a := by dsimp [θ]; field_simp
  have eb : s*((1-θ)/ε^2) = b := by
    dsimp [θ]
    field_simp
    dsimp [s]; ring
  exact ⟨θ,hθ,by simp only [pencil,smul_add,smul_smul,ea,eb]⟩

variable [MeasurableSpace F] [BorelSpace F]

/-- At every maximizing parameter, the top k-dimensional target in any
ordered eigenframe attains the exact minimum squared ellipsoid risk. -/
theorem selection_positive (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (hpos : ∀ x : Space n, x ≠ 0 → 0 < ⟪x,W x⟫) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (k : Fin n) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (hm : IsMaxOn (pencilEigenvalue W O hW R ε k) (Icc 0 1) θ)
    {v : Fin n → Space n} (hf : OrderedFrame (pencil W O R ε θ) v
      (fun i => pencilEigenvalue W O hW R ε i θ)) :
    let ev := pencilEigenvalue W O hW R ε k θ
    let K := {z : Space n | ⟪z,W z⟫ ≤ R^2}
    let riskSq := fun U : Space (k.val+1) →ₗᵢ[ℝ] Space n =>
      VectorRisk.risk K O U.toContinuousLinearMap.adjoint ε ^ 2
    0 < ev ∧ riskSq (leadingColumns hf.1 k) = ev⁻¹ ∧ IsLeast (Set.range riskSq) ev⁻¹ := by
  intro l K riskSq
  obtain ⟨t,ht,_,hp⟩ := pencil_maximum W O hW hpos hR ε k
  have hl : 0 < l := hp.trans_le (hm ht)
  have formula (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) :
      IsLeast (Quadratic.operatorDualCosts W (O.adjoint.comp O) U.toContinuousLinearMap.adjoint R ε)
        (riskSq U) := by
    obtain ⟨z,_,_,hz,_,_,hh⟩ := Ellipsoid.risk_values W O U.toContinuousLinearMap.adjoint hW hpos hR hε.le
    change IsLeast _ (VectorRisk.risk _ _ _ _ ^ 2)
    rw [hz]
    exact hh hε
  have lower (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) : l⁻¹ ≤ riskSq U := by
    obtain ⟨a,b,ha,hb,hd,hcost⟩ := (formula U).1
    obtain ⟨p,hp,he⟩ := dual_pencil W O hR hε ha hb
    let s := a*R^2+b*ε^2
    have hs : 0 ≤ s := add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
    rw [he,ContinuousLinearMap.adjoint_adjoint] at hd
    have cut := cutoff_of_dominates (scaled_frame (canonical_frame _ (pencil_symmetric W O hW R ε p)) hs) k U hd
    have val : 1 ≤ s*l := cut.trans (mul_le_mul_of_nonneg_left (hm hp) hs)
    rw [← hcost]
    exact (inv_le_iff_one_le_mul₀ hl).mpr (by simpa [mul_comm] using val)
  let U := leadingColumns hf.1 k
  let p := l⁻¹
  have hp : 0 ≤ p := inv_nonneg.mpr hl.le
  have dom := dominates_leading ((pencil_positive W O hW R ε hθ).smul_of_nonneg hp) (scaled_frame hf hp) k
    (by change 1 ≤ l⁻¹*l; rw [inv_mul_cancel₀ hl.ne'])
  have feasible : p ∈ Quadratic.operatorDualCosts W (O.adjoint.comp O) U.toContinuousLinearMap.adjoint R ε := by
    refine ⟨p*(θ/R^2),p*((1-θ)/ε^2),mul_nonneg hp (div_nonneg hθ.1 (sq_nonneg _)),
      mul_nonneg hp (div_nonneg (sub_nonneg.mpr hθ.2) (sq_nonneg _)),?_,?_⟩
    · rw [ContinuousLinearMap.adjoint_adjoint,← smul_smul,← smul_smul,← smul_add]
      exact dom
    · field_simp; ring
  have eq := le_antisymm ((formula U).2 feasible) (lower U)
  exact ⟨hl,eq,⟨⟨U,eq⟩,fun _ ⟨u,hu⟩ => hu ▸ lower u⟩⟩
end Paper.Target

