import Paper.NestedCompression
import Paper.ThresholdNorm

/-! Equality of the Schur multiplier norms under block radial compression. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts JointOuter Set
variable {s r k : ℕ} {D : Mat s r}

theorem radius_characterization (D : Mat s r) {b : ℝ} (hb : 0≤b) :
    ‖schurMultiplier D‖≤b ↔ ∀ z : Space s, z.ofLp∈schurBody D → ‖z‖≤b := by
  constructor
  · exact fun h z hz => (factor_radius_bound D z hz).trans h
  · intro h
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hb; intro Y hY
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hb; intro x hx
    apply h
    refine ⟨entries Y,x,?_,hx.le,?_⟩
    · change ‖action (entries Y)‖≤1; rw [action_entries,hY]
    · rfl

theorem radii_energy (p : Fin s → Fin k) (x : Vec s) :
    ∑ t : Fin k, (radii (fun j => (p j).val) x t)^2 = ∑ j, (x j)^2 := by
  simp_rw [radii_sq]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  simp only [Fin.val_inj]; simp

theorem rowLengths_norm (c : ChainCodes D k) (x : Space s) :
    ‖(WithLp.toLp 2 (rowLengths c x.ofLp) : Space k)‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]; exact radii_energy c.row x.ofLp

/-- Every vector of nonnegative block radii can be realized on the original
row blocks by placing each radius at one representative index. -/
theorem realize_radii (c : ChainCodes D k) (y : Vec k) (hy : ∀ t, 0≤y t) :
    ∃ z : Vec s, rowLengths c z=y := by
  classical
  choose pick hp using c.rows
  have inj : Function.Injective pick := fun x y h => (hp x).symm.trans ((congrArg c.row h).trans (hp y))
  let z := fun j => if pick (c.row j)=j then y (c.row j) else 0
  refine ⟨z,funext (fun t => ?_)⟩
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (hy t)).mp
  change radii (fun j => (c.row j).val) z t ^2=(y t)^2
  rw [radii_sq,Finset.sum_eq_single (pick t)]
  · simp [z,hp]
  · intro j _ hn
    by_cases h : c.row j=t
    · simp [z,h,Ne.symm hn]
    · simp [Fin.val_inj,h]
  · simp

theorem nested_norm_eq (c : ChainCodes D k) :
    ‖schurMultiplier D‖=‖schurMultiplier (TriangularLower.mask k)‖ := by
  apply le_antisymm
  · apply (radius_characterization D (norm_nonneg (schurMultiplier (TriangularLower.mask k)))).mpr; intro z hz
    have h := factor_radius_bound _ (WithLp.toLp 2 (rowLengths c z.ofLp)) ((radial_compression c _).mp hz)
    rwa [rowLengths_norm] at h
  · apply (radius_characterization (TriangularLower.mask k) (norm_nonneg (schurMultiplier D))).mpr; intro y hy
    obtain ⟨z,hz⟩ := realize_radii c (fun i => |y i|) (fun i => abs_nonneg _)
    let x : Space s := WithLp.toLp 2 z
    have habs : (fun i => |y i|)∈schurBody (TriangularLower.mask k) := by
      rw [schurBody_eq_factors] at hy ⊢
      exact factors_solid _ _ _ hy (by simp)
    have hx : z∈schurBody D := (radial_compression c _).mpr (by rwa [hz])
    have bound := factor_radius_bound D x hx
    have yy := rowLengths_norm c x
    have eq : ‖x‖=‖y‖ := by
      rw [←yy]; apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.real_norm_sq_eq]
      change ∑ j, (rowLengths c z j)^2=_
      simp [hz]
    rwa [eq] at bound
end Paper.Threshold


