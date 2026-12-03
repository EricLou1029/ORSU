import Paper.ExactLiftsFactors

/-! Compactness, convexity, solidity, and scaling of the exact lifts. -/
noncomputable section
namespace Paper.ExactLifts
open Set Matrix ScalarPrice
open scoped Pointwise
variable {r s : ℕ}

theorem contraction_iff_opNorm (Y : Mat s r) {ρ : ℝ} (hr : 0≤ρ) :
    contraction Y ρ ↔ ‖Y.toEuclideanLin.toContinuousLinearMap‖ ≤ ρ := by
  let L := Y.toEuclideanLin.toContinuousLinearMap
  have sq (x : Space r) : ‖L x‖^2 = ∑ j, ((Y*ᵥ x.ofLp) j)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  constructor
  · intro h
    apply L.opNorm_le_bound hr
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg hr (norm_nonneg _))
    rw [sq,mul_pow,EuclideanSpace.real_norm_sq_eq]
    exact h x.ofLp
  · intro h x
    let t : Space r := WithLp.toLp 2 x
    have le := (L.le_opNorm t).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    simpa only [sq,mul_pow,EuclideanSpace.real_norm_sq_eq] using pow_le_pow_left₀ (norm_nonneg _) le 2

private theorem contraction_scale {Y : Mat s r} {ρ a : ℝ} (hY : contraction Y ρ) :
    contraction (a • Y) (a*ρ) := by
  intro x
  simpa [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum,mul_assoc] using
    mul_le_mul_of_nonneg_left (hY x) (sq_nonneg a)

private theorem scale_factors {D : Mat s r} {ρ M a b : ℝ} {z : Vec s}
    (hz : z ∈ factors D ρ M) : (a*b) • z ∈ factors D (a*ρ) (b*M) := by
  obtain ⟨Y,c,hY,hc,he⟩ := hz
  refine ⟨a • Y,b • c,contraction_scale hY,?_,fun j => ?_⟩
  · simpa [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum] using mul_le_mul_of_nonneg_left hc (sq_nonneg b)
  · change ∑ i, D j i*(a*Y j i)*(b*c i) = (a*b)*z j
    rw [←he,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring

theorem dilate_eq_factors (D : Mat s r) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0<M) :
    (ρ*M) • factors D 1 1 = factors D ρ M := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩; simpa using scale_factors (a:=ρ) (b:=M) hy
  · intro hz
    have hi := scale_factors (a:=ρ⁻¹) (b:=M⁻¹) hz
    refine ⟨_,by simpa [hρ.ne',hM.ne'] using hi,?_⟩
    change (ρ*M) • ((ρ⁻¹*M⁻¹) • z)=z
    rw [smul_smul,show ρ*M*(ρ⁻¹*M⁻¹)=1 by field_simp,one_smul]

theorem factors_solid (D : Mat s r) (ρ M : ℝ) {z : Vec s} (hz : z ∈ factors D ρ M)
    {y : Vec s} (h : ∀ j, |y j|≤|z j|) : y ∈ factors D ρ M := by
  obtain ⟨u,hu,hs,Q,hQ,hb,he⟩ :=
    (rowLift_iff_squareLift _ _ _ _).mp ((factors_iff_rowLift _ _ _ _).mp hz)
  apply (factors_iff_rowLift _ _ _ _).mpr ((rowLift_iff_squareLift _ _ _ _).mpr ?_)
  refine ⟨u,hu,hs,Q,hQ,hb,fun j => le_trans ?_ (he j)⟩
  simpa using pow_le_pow_left₀ (abs_nonneg _) (h j) 2

theorem factors_convex (D : Mat s r) (ρ M : ℝ) : Convex ℝ (factors D ρ M) := by
  rintro z hz y hy a b ha hb hab
  obtain ⟨u,hu,hs,W,hw,he⟩ := (factors_iff_rowLift _ _ _ _).mp hz
  obtain ⟨q,hq,hq',V,hv,hf⟩ := (factors_iff_rowLift _ _ _ _).mp hy
  apply (factors_iff_rowLift _ _ _ _).mpr
  refine ⟨fun i => a*u i+b*q i,fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hq i)),?_,
    a • W+b • V,fun x => ?_,fun j => ?_⟩
  · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hs ha,mul_le_mul_of_nonneg_left hq' hb]
  · have mix (t k : ℝ) : (a*t+b*k)^2 ≤ a*t^2+b*k^2 := by
      have e := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (t-k))
      rw [show b=1-a by linarith] at e ⊢; nlinarith
    simp only [add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    calc _ ≤ ∑ j, (a*((W*ᵥx) j)^2+b*((V*ᵥx) j)^2) := Finset.sum_le_sum (fun j _ => mix _ _)
         _ = _ := Finset.sum_add_distrib
         _ ≤ (a*(ρ^2*∑ i, u i*(x i)^2) + b*(ρ^2*∑ i, q i*(x i)^2)) := by
           rw [←Finset.mul_sum,←Finset.mul_sum]
           exact add_le_add (mul_le_mul_of_nonneg_left (hw x) ha) (mul_le_mul_of_nonneg_left (hv x) hb)
         _ = _ := by
           simp only [Finset.mul_sum,←Finset.sum_add_distrib]
           apply Finset.sum_congr rfl; intro i _; ring
  · change D j ⬝ᵥ (a • W j+b • V j) = a*z j+b*y j
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,he,hf]; rfl

theorem factors_compact (D : Mat s r) {ρ M : ℝ} (hρ : 0≤ρ) (hM : 0≤M) :
    IsCompact (factors D ρ M) := by
  classical
  let K : Set (Mat s r) := {Y | contraction Y ρ}
  let V : Set (Vec r) := {c | ∑ i, (c i)^2≤M^2}
  have ck : IsClosed K := by
    change IsClosed {Y : Mat s r | ∀ x : Vec r, ∑ j, ((Y*ᵥx) j)^2 ≤ ρ^2*∑ i, (x i)^2}
    rw [Set.ofPred_forall]
    apply isClosed_iInter; intro x
    apply isClosed_le _ continuous_const
    simp only [mulVec,dotProduct]; fun_prop
  have kcompact : IsCompact K := by
    apply (isCompact_univ_pi (fun _ : Fin s => isCompact_univ_pi (fun _ : Fin r => isCompact_Icc (a:= -ρ) (b:=ρ)))).of_isClosed_subset ck
    intro Y h j _ i _
    have H := h (Pi.single i 1)
    have unit : (∑ k, ((Pi.single i (1:ℝ) : Vec r) k)^2)=1 := by
      rw [Finset.sum_eq_single i (by intro k _ hi; simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
    rw [unit,mul_one] at H
    have e := (Finset.single_le_sum (f:=fun k => ((Y*ᵥPi.single i 1) k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans H
    have coordinate : (Y*ᵥPi.single i 1) j = Y j i := by
      change (∑ k, Y j k*((Pi.single i (1:ℝ) : Vec r) k)) = _
      rw [Finset.sum_eq_single i (by intro k _ hi; simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
    rw [coordinate] at e
    exact ⟨by nlinarith,by nlinarith⟩
  have vcompact : IsCompact V := by
    apply (isCompact_univ_pi (fun _ : Fin r => isCompact_Icc (a:= -M) (b:=M))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const)
    intro v hv i _
    have e := (Finset.single_le_sum (f:=fun k => (v k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hv
    exact ⟨by nlinarith,by nlinarith⟩
  let F := fun p : Mat s r × Vec r => fun j => ∑ i, D j i*p.1 j i*p.2 i
  have eq : factors D ρ M = F '' (K ×ˢ V) := by
    ext z; constructor
    · rintro ⟨Y,c,hY,hc,he⟩; exact ⟨(Y,c),⟨hY,hc⟩,funext he⟩
    · rintro ⟨⟨Y,c⟩,⟨hY,hc⟩,rfl⟩; exact ⟨Y,c,hY,hc,fun _ => rfl⟩
  rw [eq]
  exact (kcompact.prod vcompact).image (by dsimp [F]; fun_prop)

end Paper.ExactLifts
