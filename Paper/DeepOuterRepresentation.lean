import Paper.DeepOuterRealization
import Paper.JointOuter
/-! Semidefinite and coordinate geometry of the explicit deep-tail body. -/
noncomputable section
namespace Paper.DeepOuter
open ScalarPrice ExactLifts PaperGeometry JointOuter Set
open scoped RealInnerProductSpace
variable {n r s : ℕ} {v : Fin n → Space n}

def maskedTail (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s)) (b : Vec s) (θ : ℝ) :
    Space n →ₗ[ℝ] Vec s where
  toFun x := mask b θ (e x).snd.ofLp
  map_add' x y := by funext j; by_cases h : b j<θ <;> simp [mask,h]
  map_smul' t x := by funext j; by_cases h : b j<θ <;> simp [mask,h]

theorem body_compact_convex (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (a : Vec r) (b : Vec s) (θ : ℝ) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) :
    IsCompact (body e a b θ δ M) ∧ Convex ℝ (body e a b θ δ M) := by
  let T := factors (symbol a b θ) (2*δ) M
  let f := maskedTail e b θ
  have he : body e a b θ δ M = Metric.closedBall 0 M ∩ f ⁻¹' T := by
    ext x; simp [body,Metric.mem_closedBall,f,T,maskedTail]
  rw [he]
  exact ⟨(isCompact_closedBall _ _).inter_right ((factors_compact _ (by positivity) hm).isClosed.preimage
    f.continuous_of_finiteDimensional),(convex_closedBall _ _).inter ((factors_convex _ _ _).linear_preimage f)⟩

theorem body_semidefinite (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (a : Vec r) (b : Vec s) (θ : ℝ) {δ M : ℝ} (hd : 0<δ) (hm : 0≤M) (x : Space n) :
    x∈body e a b θ δ M ↔ (ballBlock x M).PosSemidef ∧
      linearLift (symbol a b θ) (2*δ) M (mask b θ (e x).snd.ofLp) := by
  rw [ballBlock_iff _ hm,←rowLift_iff_linearLift _ (by positivity),←factors_iff_rowLift]; rfl

theorem body_nominal_solid (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n)
    (a : Vec r) (b : Vec s) (θ δ M : ℝ) :
    nominalSolid (body (frameSplit hv idx) a b θ δ M) v := by
  intro x hx y hy
  obtain ⟨hb,ht⟩ := hx
  constructor
  · apply le_trans _ hb; apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←frame_parseval hv,←frame_parseval hv]
    apply Finset.sum_le_sum; intro i _
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
  · apply factors_solid _ _ _ ht; intro j
    by_cases h : b j<θ
    · simpa only [mask,h,if_true,tail_coordinate] using hy (idx (.inr j))
    · simp [mask,h]

theorem body_nominal_square_convex (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n)
    (a : Vec r) (b : Vec s) (θ δ : ℝ) {M : ℝ} (hm : 0≤M) :
    Convex ℝ (nominalSquares v '' body (frameSplit hv idx) a b θ δ M) := by
  rintro _ ⟨x,⟨hx',hxT⟩,rfl⟩ _ ⟨y,⟨hy',hyT⟩,rfl⟩ f g hf hg hfg
  let T := factors (symbol a b θ) (2*δ) M
  let e := frameSplit hv idx
  let p := fun i => Real.sqrt (f*⟪v i,x⟫^2+g*⟪v i,y⟫^2)
  let z := (frameBasis hv).repr.symm (WithLp.toLp 2 p)
  have val (i) : ⟪v i,z⟫^2 = f*⟪v i,x⟫^2+g*⟪v i,y⟫^2 := by
    have cr : ⟪v i,z⟫ = p i := by
      rw [←frameBasis_apply hv,←OrthonormalBasis.repr_apply_apply]; simp [z]
    rw [cr]; exact Real.sq_sqrt (by positivity)
  refine ⟨z,⟨?_,?_⟩,funext val⟩
  · apply le_of_sq_le_sq _ hm
    rw [←frame_parseval hv]; simp only [val,Finset.sum_add_distrib,←Finset.mul_sum,frame_parseval hv]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hf,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' 2) hg]
  · let sq := fun u : Vec s => fun i => (u i)^2
    have cv : Convex ℝ (sq '' T) := convex_coordinate_squares _ _ _
    obtain ⟨t,ht,he⟩ := cv (mem_image_of_mem sq hxT) (mem_image_of_mem sq hyT) hf hg hfg
    apply factors_solid _ _ _ ht; intro j
    have he' := congrFun he j
    change (t j)^2=f*(mask b θ (e x).snd.ofLp j)^2+g*(mask b θ (e y).snd.ofLp j)^2 at he'
    by_cases hj : b j<θ
    · apply le_of_sq_le_sq _ (abs_nonneg _)
      simp only [sq_abs,mask,hj,if_true] at he' ⊢
      change ((frameSplit hv idx z).snd j)^2 ≤ (t j)^2
      rw [he',tail_coordinate,val]; simp only [e,tail_coordinate,le_refl]
    · simp [mask,hj]

end Paper.DeepOuter
