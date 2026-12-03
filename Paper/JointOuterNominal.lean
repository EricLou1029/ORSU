import Paper.JointOuterGeometry
import Paper.JointOuterCoordinates

/-! Geometry of the outer set in the original Euclidean state space. -/
noncomputable section
namespace Paper.JointOuter
open ExactLifts Matrix ScalarPrice PaperGeometry Set
open scoped RealInnerProductSpace
variable {n r s : ℕ} {v : Fin n → Space n}

def nominalSquares (v : Fin n → Space n) (x : Space n) := fun i => ⟪v i,x⟫^2

private theorem tail_coord (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n) (x : Space n) (j) :
    ((frameSplit hv idx x).snd) j=⟪v (idx (.inr j)),x⟫ := by
  have eq := (frameSplit hv idx).inner_map_map (v (idx (.inr j))) x
  rw [frameSplit_tail] at eq
  change ⟪(0:Space r),(frameSplit hv idx x).fst⟫+
    ⟪EuclideanSpace.basisFun (Fin s) ℝ j,(frameSplit hv idx x).snd⟫=_ at eq
  simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using eq

theorem opBody_compact_convex (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (a : Vec r) (b : Vec s) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) :
    IsCompact (opBody e (coordDiag a) (coordDiag b) δ M) ∧ Convex ℝ (opBody e (coordDiag a) (coordDiag b) δ M) := by
  let f : Space n →ₗ[ℝ] Vec s := (WithLp.linearEquiv 2 ℝ (Vec s)).toLinearMap.comp
    (((WithLp.sndL 2 ℝ (Space r) (Space s)).toLinearMap).comp e.toLinearMap)
  let S := tailFactors (gapMatrix a b) (2*δ) M
  have he : opBody e (coordDiag a) (coordDiag b) δ M = Metric.closedBall 0 M ∩ f ⁻¹' S := by
    ext x; rw [opBody_iff_tailFactors e a b hd hm]; simp [Metric.mem_closedBall,S,f]
  rw [he]
  exact ⟨(isCompact_closedBall _ _).inter_right ((tailFactors_compact _ _ _ hm).isClosed.preimage
    f.continuous_of_finiteDimensional), (convex_closedBall _ _).inter ((tailFactors_convex _ _ _).linear_preimage f)⟩

theorem opBody_nominal_solid (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n)
    (a : Vec r) (b : Vec s) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) :
    let C := opBody (frameSplit hv idx) (coordDiag a) (coordDiag b) δ M
    ∀ x ∈ C, ∀ y : Space n, (∀ i,|⟪v i,y⟫|≤|⟪v i,x⟫|) → y∈C := by
  dsimp only
  intro x hx y hy
  have test := opBody_iff_tailFactors (frameSplit hv idx) a b hd hm
  obtain ⟨hb,ht⟩ := (test _).mp hx
  apply (test _).mpr
  constructor
  · apply le_trans _ hb; apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←frame_parseval hv,←frame_parseval hv]
    apply Finset.sum_le_sum; intro i _
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
  · apply tailFactors_solid _ _ _ ht; intro j; simpa only [tail_coord] using hy (idx (.inr j))

theorem opBody_nominal_square_convex (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n)
    (a : Vec r) (b : Vec s) {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) :
    let C := opBody (frameSplit hv idx) (coordDiag a) (coordDiag b) δ M
    Convex ℝ (nominalSquares v '' C) := by
  dsimp only
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ f g hf hg hfg
  let T := tailFactors (gapMatrix a b) (2*δ) M
  let e := frameSplit hv idx
  have test := opBody_iff_tailFactors e a b hd hm
  obtain ⟨hx',hxT⟩ := (test x).mp hx
  obtain ⟨hy',hyT⟩ := (test y).mp hy
  let p := fun i => Real.sqrt (f*⟪v i,x⟫^2+g*⟪v i,y⟫^2)
  let z := (frameBasis hv).repr.symm (WithLp.toLp 2 p)
  have zcoord (i) : ⟪v i,z⟫ = p i := by
    rw [←frameBasis_apply hv,←OrthonormalBasis.repr_apply_apply]
    simp [z]
  have val (i) : ⟪v i,z⟫^2 = f*⟪v i,x⟫^2+g*⟪v i,y⟫^2 := by
    rw [zcoord]; exact Real.sq_sqrt (by positivity)
  refine ⟨z,(test z).mpr ⟨?_,?_⟩,funext val⟩
  · apply le_of_sq_le_sq _ hm
    rw [←frame_parseval hv]; simp only [val,Finset.sum_add_distrib,←Finset.mul_sum,frame_parseval hv]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) hf,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' 2) hg]
  · let sq := fun u : Vec s => fun i => (u i)^2
    have cv : Convex ℝ (sq '' T) := tailFactors_squares _ _ _
    obtain ⟨t,ht,he⟩ := cv (mem_image_of_mem sq hxT) (mem_image_of_mem sq hyT) hf hg hfg
    apply tailFactors_solid _ _ _ ht
    intro j
    have he' := congrFun he j
    change (t j)^2 = f*((e x).snd j)^2+g*((e y).snd j)^2 at he'
    apply le_of_sq_le_sq _ (abs_nonneg _)
    simp only [sq_abs]
    change ((frameSplit hv idx z).snd j)^2 ≤ (t j)^2
    rw [he',tail_coord,val]; simp only [e,tail_coord,le_refl]

end Paper.JointOuter
