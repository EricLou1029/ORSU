import Paper.GaussianBlockRadii
/-! The triangular body on a finite Hilbert direct sum and its scalar-coordinate realization. -/
noncomputable section
namespace Paper.HilbertBlocks
open ScalarPrice ExactLifts JointOuter Threshold Matrix Set
open scoped RealInnerProductSpace Pointwise
variable {k s : ℕ} {d : Fin k → ℕ}
variable {E : Fin k → Type*} [∀ t, NormedAddCommGroup (E t)] [∀ t, InnerProductSpace ℝ (E t)]

def blockBody (E : Fin k → Type*) [∀ t, NormedAddCommGroup (E t)] [∀ t, InnerProductSpace ℝ (E t)] :
    Set (PiLp 2 E) :=
  {x | ∃ Y : Space k →L[ℝ] PiLp 2 E, ∃ c : Space k, ‖Y‖≤1 ∧ ‖c‖≤1 ∧
    ∀ t, x t = ∑ i : Fin k, if i≤t then (c i) • ((Y (EuclideanSpace.basisFun (Fin k) ℝ i)) t) else 0}

def symbol (idx : Fin s ≃ ((t : Fin k) × Fin (d t))) : Mat s k :=
  fun j i => if i≤(idx j).1 then 1 else 0

def codes (idx : Fin s ≃ ((t : Fin k) × Fin (d t))) (hd : ∀ t, 0<d t) : ChainCodes (symbol idx) k where
  row j := (idx j).1
  col i := i.val
  rows t := ⟨idx.symm ⟨t,⟨0,hd t⟩⟩,by simp⟩
  cols t := ⟨t,rfl⟩
  pattern _ _ := rfl

def frame (idx : Fin s ≃ ((t : Fin k) × Fin (d t))) (b : ∀ t, OrthonormalBasis (Fin (d t)) ℝ (E t)) :
    OrthonormalBasis (Fin s) ℝ (PiLp 2 E) := (Pi.orthonormalBasis b).reindex idx.symm

theorem frame_apply (idx : Fin s ≃ ((t : Fin k) × Fin (d t))) (b : ∀ t, OrthonormalBasis (Fin (d t)) ℝ (E t))
    (x : PiLp 2 E) (j : Fin s) : (frame idx b).repr x j = (b (idx j).1).repr (x (idx j).1) (idx j).2 := by
  rw [frame,OrthonormalBasis.repr_reindex]; rfl

theorem frame_symm (idx : Fin s ≃ ((t : Fin k) × Fin (d t))) (b : ∀ t, OrthonormalBasis (Fin (d t)) ℝ (E t))
    (x : PiLp 2 E) (t : Fin k) (l : Fin (d t)) :
    (frame idx b).repr x (idx.symm ⟨t,l⟩) = (b t).repr (x t) l := by
  rw [frame_apply]
  exact congrArg (fun p : ((t : Fin k) × Fin (d t)) => (b p.1).repr (x p.1) p.2) (idx.apply_symm_apply ⟨t,l⟩)
theorem block_lengths (idx : Fin s ≃ ((t : Fin k) × Fin (d t))) (hd : ∀ t,0<d t)
    (b : ∀ t, OrthonormalBasis (Fin (d t)) ℝ (E t)) (x : PiLp 2 E) (t : Fin k) :
    rowLengths (codes idx hd) ((frame idx b).repr x).ofLp t = ‖x t‖ := by
  unfold rowLengths radii
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
  rw [←(b t).repr.norm_map (x t),EuclideanSpace.real_norm_sq_eq]
  have eq := Equiv.sum_comp idx (fun p => if p.1=t then ((b p.1).repr (x p.1) p.2)^2 else 0)
  simp only [Fintype.sum_sigma,Finset.sum_ite_irrel,Finset.sum_const_zero] at eq
  simpa [codes,frame_apply,Fin.val_inj] using eq

private theorem post_contract {V W U : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup U]
    [NormedSpace ℝ V] [NormedSpace ℝ W] [NormedSpace ℝ U] (u : W ≃ₗᵢ[ℝ] U) (Y : V →L[ℝ] W) (h : ‖Y‖≤1) :
    ‖u.toContinuousLinearEquiv.toContinuousLinearMap.comp Y‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z; simpa using (Y.le_opNorm z).trans (mul_le_mul_of_nonneg_right h (norm_nonneg z))

theorem block_membership (idx : Fin s ≃ ((t : Fin k) × Fin (d t)))
    (b : ∀ t, OrthonormalBasis (Fin (d t)) ℝ (E t)) (x : PiLp 2 E) :
    x∈blockBody E ↔ ((frame idx b).repr x).ofLp∈schurBody (symbol idx) := by
  let u := (frame idx b).repr
  let basis := EuclideanSpace.basisFun (Fin k) ℝ
  have coordinate (Y : Space k →L[ℝ] PiLp 2 E) (c : Space k) (t : Fin k) (l : Fin (d t)) :
      (b t).repr (∑ i : Fin k, if i≤t then (c i) • ((Y (basis i)) t) else 0) l =
        (((symbol idx).hadamard (entries (u.toContinuousLinearEquiv.toContinuousLinearMap.comp Y))) *ᵥc.ofLp) (idx.symm ⟨t,l⟩) := by
    change ((EuclideanSpace.proj (𝕜:=ℝ) l).comp (b t).repr.toContinuousLinearEquiv.toContinuousLinearMap) _ = _
    rw [map_sum]; change (∑ i : Fin k, (b t).repr (if i≤t then (c i) • ((Y (basis i)) t) else 0) l)=_
    apply Finset.sum_congr rfl
    intro i _
    have h : entries (u.toContinuousLinearEquiv.toContinuousLinearMap.comp Y) (idx.symm ⟨t,l⟩) i =
        (b t).repr ((Y (basis i)) t) l := by
      rw [entries_basis]; simp only [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,map_one,one_mul]
      change u (Y (EuclideanSpace.single i 1)) (idx.symm ⟨t,l⟩) = _
      simpa only [basis,EuclideanSpace.basisFun_apply] using frame_symm idx b (Y (basis i)) t l
    by_cases hi : i≤t <;> simp [symbol,hi,h,Matrix.hadamard_apply,mul_comm]
  constructor
  · rintro ⟨Y,c,hY,hc,h⟩
    refine ⟨entries (u.toContinuousLinearEquiv.toContinuousLinearMap.comp Y),c,?_,hc,?_⟩
    · change ‖action (entries _)‖≤1; rw [action_entries]; exact post_contract u Y hY
    · funext j
      obtain ⟨⟨t,l⟩,rfl⟩ := idx.symm.surjective j
      rw [←coordinate,←h,frame_symm]
  · rintro ⟨W,c,hW,hc,he⟩
    let Y := u.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (action W)
    refine ⟨Y,c,post_contract u.symm (action W) hW,hc,?_⟩
    intro t
    apply (b t).repr.injective
    ext l
    rw [coordinate Y c t l]
    have eq : u.toContinuousLinearEquiv.toContinuousLinearMap.comp Y=action W := by ext z i; change (u (u.symm (action W z))) i=_; simp
    rw [eq,entries_action,he,frame_symm]

theorem gauge_coordinates (idx : Fin s ≃ ((t : Fin k) × Fin (d t)))
    (b : ∀ t, OrthonormalBasis (Fin (d t)) ℝ (E t)) (x : PiLp 2 E) :
    gauge (blockBody E) x = gauge (schurBody (symbol idx)) ((frame idx b).repr x).ofLp := by
  rw [gauge_def',gauge_def']; congr 1; ext a
  simp only [Set.mem_ofPred_eq,Set.mem_Ioi,block_membership idx b,map_smul]; rfl

theorem block_gauge (idx : Fin s ≃ ((t : Fin k) × Fin (d t))) (hd : ∀ t,0<d t)
    (b : ∀ t, OrthonormalBasis (Fin (d t)) ℝ (E t)) (x : PiLp 2 E) :
    gauge (blockBody E) x = gauge (schurBody (TriangularLower.mask k)) (fun t => ‖x t‖) := by
  rw [gauge_coordinates idx b,radial_gauge (codes idx hd)]
  congr 1; funext t; exact block_lengths idx hd b x t
end Paper.HilbertBlocks
