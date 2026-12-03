import Paper.TargetSelection
import Paper.RankOne

/-! The one-dimensional selection criterion has an endpoint maximizer. -/
noncomputable section
namespace Paper.Target
attribute [local instance] Classical.propDecidable
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem eigenvalue_of_frame {H : Endom n} (hs : H.IsSymmetric) {v : Fin n → Space n} {a : Fin n → ℝ}
    (hf : OrderedFrame H v a) (k : Fin n) : eigenvalue H hs k=a k := by
  have eq := orderedFrame_weyl (canonical_frame H hs) hf k
  rw [sub_self,norm_zero,abs_nonpos_iff,sub_eq_zero] at eq; exact eq

theorem gram_top (O : Space (n+1) →L[ℝ] F) :
    eigenvalue (O.adjoint.comp O) O.isPositive_adjoint_comp_self.isSymmetric 0 = ‖O‖^2 := by
  let H := O.adjoint.comp O
  let h := O.isPositive_adjoint_comp_self
  let a := eigenvalue H h.isSymmetric
  let v := h.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
  have f : OrderedFrame H v a := canonical_frame _ _
  have ident (x) : ⟪H x,x⟫=‖O x‖^2 := by change ⟪O.adjoint (O x),x⟫=_; rw [O.adjoint_inner_left,real_inner_self_eq_norm_sq]
  have eval : ‖O (v 0)‖^2=a 0 := by
    rw [←ident,f.2.2,real_inner_smul_left,real_inner_self_eq_norm_sq,f.1.norm_eq_one]; ring
  have nn : 0≤a 0 := eval ▸ sq_nonneg _
  change a 0=_
  apply le_antisymm
  · rw [←eval]; apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    simpa [f.1.norm_eq_one] using O.le_opNorm (v 0)
  · have norm : ‖O‖≤Real.sqrt (a 0) := by
      apply O.opNorm_le_bound (Real.sqrt_nonneg _); intro x
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow,Real.sq_sqrt nn,←ident]
      exact orderedFrame_rayleigh h f x
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr norm).trans_eq (Real.sq_sqrt nn)

variable [MeasurableSpace F] [BorelSpace F]
theorem scalar_endpoint (W : Endom (n+1)) (O : Space (n+1) →L[ℝ] F) (hW : W.IsPositive)
    (hp : ∀ x : Space (n+1),x≠0 → 0<⟪x,W x⟫) {R ε : ℝ} (hr : 0<R) (he : 0<ε) :
    let w := eigenvalue W hW.isSymmetric 0
    let f := pencilEigenvalue W O hW R ε 0
    let K := {z : Space (n+1) | ⟪z,W z⟫≤R^2}
    (∃ θ : ℝ, (θ=0 ∨ θ=1) ∧ IsMaxOn f (Icc 0 1) θ ∧ f θ=max (w/R^2) (‖O‖^2/ε^2)) ∧
    IsLeast (range (fun U : Space 1 →ₗᵢ[ℝ] Space (n+1) => VectorRisk.risk K O U.toContinuousLinearMap.adjoint ε^2))
      (if O=0 then R^2/w else min (R^2/w) (ε^2/‖O‖^2)) := by
  intro w f K
  let H := O.adjoint.comp O
  have wF := canonical_frame W hW.isSymmetric
  have hF := canonical_frame H O.isPositive_adjoint_comp_self.isSymmetric
  have zero : f 0=‖O‖^2/ε^2 := by
    have e : pencil W O R ε 0=(ε^2)⁻¹ • H := by ext x; simp [pencil,H,smul_apply]
    have F0 := scaled_frame hF (s:=(ε^2)⁻¹) (by positivity)
    rw [←e] at F0
    change eigenvalue _ _ 0=_
    rw [eigenvalue_of_frame _ F0,gram_top]; ring
  have one : f 1=w/R^2 := by
    have e : pencil W O R ε 1=(R^2)⁻¹ • W := by simp [pencil]
    have F1 := scaled_frame wF (s:=(R^2)⁻¹) (by positivity)
    rw [←e] at F1
    change eigenvalue _ _ 0=_
    rw [eigenvalue_of_frame _ F1]; dsimp [w]; ring
  have bound {θ} (ht : θ∈Icc (0:ℝ) 1) : f θ≤max (w/R^2) (‖O‖^2/ε^2) := by
    let hs := pencil_symmetric W O hW R ε θ
    let u := hs.eigenvectorBasis finrank_euclideanSpace_fin 0
    have fr := canonical_frame _ hs
    have unit : ‖u‖=1 := fr.1.norm_eq_one _
    have v : ⟪pencil W O R ε θ u,u⟫=f θ := by rw [fr.2.2,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]; simp [f,pencilEigenvalue]
    have p := orderedFrame_rayleigh hW wF u
    have q := orderedFrame_rayleigh O.isPositive_adjoint_comp_self hF u
    rw [unit] at p q
    rw [gram_top] at q
    rw [←v]
    change ⟪(θ/R^2) • W u + ((1-θ)/ε^2) • H u,u⟫ ≤ _
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    let b := max (w/R^2) (‖O‖^2/ε^2)
    have c₁ : ⟪W u,u⟫/R^2≤b := (div_le_div_of_nonneg_right (by simpa [w] using p : ⟪W u,u⟫≤w) (sq_nonneg _)).trans (le_max_left ..)
    have c₂ : ⟪H u,u⟫/ε^2≤b := (div_le_div_of_nonneg_right (by simpa [H] using q : ⟪H u,u⟫≤‖O‖^2) (sq_nonneg _)).trans (le_max_right ..)
    calc _ = θ*(⟪W u,u⟫/R^2)+(1-θ)*(⟪H u,u⟫/ε^2) := by ring
         _ ≤ θ*b+(1-θ)*b := add_le_add (mul_le_mul_of_nonneg_left c₁ ht.1) (mul_le_mul_of_nonneg_left c₂ (sub_nonneg.mpr ht.2))
         _ = b := by ring
  obtain ⟨z,hz,eq⟩ : ∃ θ : ℝ, (θ=0 ∨ θ=1) ∧ f θ=max (w/R^2) (‖O‖^2/ε^2) := by
    rcases le_total (w/R^2) (‖O‖^2/ε^2) with h|h
    · exact ⟨0,Or.inl rfl,zero.trans (max_eq_right h).symm⟩
    · exact ⟨1,Or.inr rfl,one.trans (max_eq_left h).symm⟩
  have mz : IsMaxOn f (Icc 0 1) z := fun y hy => eq ▸ bound hy
  have zi : z∈Icc (0:ℝ) 1 := by rcases hz with h|h <;> rw [h] <;> norm_num
  obtain ⟨_,_,least⟩ := selection_positive W O hW hp hr he 0 zi mz (canonical_frame _ (pencil_symmetric W O hW R ε z))
  refine ⟨⟨z,hz,mz,eq⟩,?_⟩
  have wp : 0<w := by
    let u := hW.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin 0
    have h := hp u (wF.1.ne_zero _)
    rw [wF.2.2,real_inner_smul_right,real_inner_self_eq_norm_sq,wF.1.norm_eq_one] at h
    simpa [w] using h
  suffices e : (f z)⁻¹=(if O=0 then R^2/w else min (R^2/w) (ε^2/‖O‖^2)) from e ▸ least
  rw [eq]
  by_cases oh : O=0
  · simp [oh,max_eq_left (div_nonneg wp.le (sq_nonneg R)),inv_div]
  · rw [if_neg oh]
    have o := div_pos (sq_pos_of_pos (norm_pos_iff.mpr oh)) (sq_pos_of_pos he)
    have u := div_pos wp (sq_pos_of_pos hr)
    rcases le_total (w/R^2) (‖O‖^2/ε^2) with cmp|cmp
    · have rev := (inv_le_inv₀ o u).mpr cmp
      simp only [inv_div,max_eq_right cmp,min_eq_right (by simpa only [inv_div] using rev)]
    · have rev := (inv_le_inv₀ u o).mpr cmp
      simp only [inv_div,max_eq_left cmp,min_eq_left (by simpa only [inv_div] using rev)]
end Paper.Target
