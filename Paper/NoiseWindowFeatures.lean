import Paper.NoiseWindowProjection
import Paper.SpectralPrior
import Paper.NestedNorm

/-! The retained features and their exact zero extension in the full deep-tail body. -/
noncomputable section
namespace Paper.NoiseWindow
open Set ScalarPrice PaperGeometry SpectralRecovery Threshold ExactLifts
open scoped RealInnerProductSpace
variable {n r s t w u z : ℕ} {v : Fin n → Space n}

theorem coord_project (hv : Orthonormal ℝ v) (W : Fin u ⊕ Fin z ≃ Fin n)
    (x : Space n) (i : Fin n) : ⟪v i,projection (frameSplit hv W) x⟫ =
    if i∈range (fun j => W (.inl j)) then ⟪v i,x⟫ else 0 := by
  classical
  obtain ⟨j,rfl⟩ := W.surjective i
  rw [←(frameSplit hv W).inner_map_map,projected]
  cases j with
  | inl j =>
    rw [if_pos (mem_range_self j),←(frameSplit hv W).inner_map_map (v _) x,frameSplit_head]
    change ⟪_,_⟫+⟪(0:Space z),0⟫=⟪_,_⟫+⟪(0:Space z),_⟫; simp
  | inr j =>
    rw [if_neg (show W (.inr j) ∉ range (fun i : Fin u => W (.inl i)) by
      rintro ⟨i,h⟩; cases W.injective h),frameSplit_tail]
    change ⟪(0:Space u),_⟫+⟪_,(0:Space z)⟫=0; simp

theorem norm_project (e : Split n u z) (x : Space n) : ‖projection e x‖≤‖x‖ := by
  rw [←e.norm_map,projected,WithLp.norm_toLp_fst,←e.norm_map x]; exact WithLp.norm_fst_le _ _

private theorem coord_tail (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n)
    (x : Space n) (j) : (frameSplit hv idx x).snd j=⟪v (idx (.inr j)),x⟫ := by
  have eq := (frameSplit hv idx).inner_map_map (v (idx (.inr j))) x
  rw [frameSplit_tail] at eq
  change ⟪(0:Space r),_⟫+⟪EuclideanSpace.basisFun (Fin s) ℝ j,(frameSplit hv idx x).snd⟫=_ at eq
  simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using eq

theorem restricted_features (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n)
    (ι : Fin t ↪ Fin s) (ρ : Fin w ↪ Fin t) (W : Fin u ⊕ Fin z ≃ Fin n)
    (retain : ∀ j : Fin t, j∈range ρ ↔ idx (.inr (ι j))∈range (fun k => W (.inl k)))
    (g : Vec t) (α : Vec r) (δ M : ℝ) (x : Space n) :
    let e := frameSplit hv idx
    let P := projection (frameSplit hv W)
    let B := cauchy g α
    let S := schurPrior B
    let S' := schurPrior (cauchy (g ∘ ρ) α)
    let J := features e ι g δ M
    let J' := features e (ρ.trans ι) (g ∘ ρ) δ M
    (J x∈S → J' x∈S') ∧ (J' x∈S' ↔ J (P x)∈S) := by
  classical
  intro e P B S S' J J'
  have eq : (J (P x)).ofLp=pad ρ (J' x).ofLp := by
    funext j
    change 2⁻¹*(g j/(δ*M)*(frameSplit hv idx (P x)).snd (ι j))=_
    rw [coord_tail,coord_project]
    by_cases h : j∈range ρ
    · obtain ⟨i,rfl⟩ := h
      rw [if_pos ((retain _).mp (mem_range_self _)),pad_in]
      change _=2⁻¹*(g (ρ i)/(δ*M)*(frameSplit hv idx x).snd _)
      rw [coord_tail]; rfl
    · rw [if_neg ((retain j).not.mp h),pad_out ρ _ h,mul_zero,mul_zero]
  constructor
  · intro h
    exact restrict_body B ρ (show (J x).ofLp∈schurBody B from h)
  · change (J' x).ofLp∈schurBody (B.submatrix ρ id) ↔ (J (P x)).ofLp∈schurBody B
    rw [row_restrict_iff,eq]

end Paper.NoiseWindow
