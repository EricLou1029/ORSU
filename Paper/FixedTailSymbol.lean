import Paper.FixedTailExperiment
import Paper.CauchyMoment

/-! Exact invertible coordinate weighting of the effective tail by the spectral gaps. -/
noncomputable section
namespace Paper.FixedExperiment
open Set ScalarPrice PaperGeometry ExactLifts JointOuter Threshold SpectralRecovery Matrix
open scoped RealInnerProductSpace
variable {r s : ℕ}

private def unweight (g : Vec s) (a : Vec r) (Y : Mat s r) : Mat s r :=
  fun j i => Y j i/(g j+a i)

private theorem unweight_residual (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (τ : ℝ) (Y : Mat s r) :
    LocalGraph.residual (coordDiag (fun i => τ+a i)) (coordDiag (fun j => τ-g j))
      (action (unweight g a Y))=action Y := by
  rw [LocalGraph.residual,←residual_action]
  congr 1; ext j i
  change ((τ+a i)-(τ-g j))*(Y j i/(g j+a i))=Y j i
  rw [show (τ+a i)-(τ-g j)=g j+a i by ring]
  field_simp [(add_pos_of_pos_of_nonneg (hg j) (ha i)).ne']

private theorem weight_output (g : Vec s) (a : Vec r) (Y : Mat s r) (u : Space r) :
    coordDiag g (action (unweight g a Y) u)=action ((cauchy g a).hadamard Y) u := by
  ext j; rw [diagonal_coordinate,action_coord,action_coord]
  change g j*(∑ i, (Y j i/(g j+a i))*u i)=∑ i, (g j/(g j+a i)*Y j i)*u i
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

theorem tail_symbol_image (c : Geometry (Space r) (Space s)) (τ : ℝ) (g : Vec s) (a : Vec r)
    (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (head : c.H=coordDiag (fun i => τ+a i)) (tail : c.L=coordDiag (fun j => τ-g j)) :
    (c.M⁻¹ • coordDiag g) '' tailSet c=schurPrior (cauchy g a) := by
  have mp := c.amplitude_pos
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨u,hu,X,hX,rfl⟩,rfl⟩
    let W := Matrix.toEuclideanLin.symm X.toLinearMap
    have ax : action W=X := ContinuousLinearMap.ext (fun y => LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply X.toLinearMap) y)
    let Y := JointOuter.residual (gapMatrix (fun i => τ+a i) (fun j => τ-g j)) W
    have wy : unweight g a Y=W := by
      ext j i; change (((τ+a i)-(τ-g j))*W j i)/(g j+a i)=W j i
      rw [show (τ+a i)-(τ-g j)=g j+a i by ring]; field_simp [(add_pos_of_pos_of_nonneg (hg j) (ha i)).ne']
    have arg : ‖c.M⁻¹ • u‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr mp),←div_eq_inv_mul,div_le_one mp]; exact hu
    refine ⟨Y,c.M⁻¹ • u,?_,arg,?_⟩
    · change ‖action Y‖≤1
      rw [show action Y=LocalGraph.residual c.H c.L X by rw [head,tail,←ax]; exact residual_action ..]
      exact hX
    · have eq := weight_output g a Y u
      rw [wy,ax] at eq
      have same : action ((cauchy g a).hadamard Y) (c.M⁻¹ • u)=c.M⁻¹ • coordDiag g (X u) := by rw [map_smul,eq]
      exact congrArg (fun v : Space s => v.ofLp) same
  · rintro z ⟨Y,u,hY,hu,eq⟩
    let X := action (unweight g a Y)
    refine ⟨X (c.M • u),⟨c.M • u,?_,X,?_,rfl⟩,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos mp]
      simpa using mul_le_mul_of_nonneg_left hu mp.le
    · change ‖LocalGraph.residual c.H c.L X‖≤1
      rw [head,tail,unweight_residual g a hg ha]; exact hY
    · change c.M⁻¹ • coordDiag g (X (c.M • u))=z
      rw [map_smul,map_smul,inv_smul_smul₀ mp.ne',weight_output]
      exact WithLp.ofLp_injective 2 eq
end Paper.FixedExperiment
