import Paper.NuclearDual
import Paper.Threshold
import Paper.TriangularSingularValues

/-! Trace duality gives the support function of every Schur body and the uniform-vector
test for the triangular projection. -/
noncomputable section
namespace Paper.NuclearDual
open Set ScalarPrice ExactLifts JointOuter Threshold Matrix Finset Real
open scoped RealInnerProductSpace
variable {s r : ℕ}

theorem pairing_entries (D Y : Mat s r) :
    pairing D.toEuclideanLin Y.toEuclideanLin = ∑ j,∑ i,D j i*Y j i := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  rw [pairing_basis _ _ b,Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [b,EuclideanSpace.basisFun_apply,Matrix.mulVec, dotProduct,Pi.single_apply]

def weighted (D : Mat s r) (u : Vec s) (c : Space r) : Mat s r := fun j i => u j*D j i*c i

theorem pairing_weighted (D Y : Mat s r) (u : Vec s) (c : Space r) :
    pairing (weighted D u c).toEuclideanLin Y.toEuclideanLin =
    ∑ j,u j*((D.hadamard Y) *ᵥ c.ofLp) j := by
  rw [pairing_entries]
  apply sum_congr rfl; intro j _
  rw [mulVec,dotProduct,mul_sum]
  apply sum_congr rfl; intro i _
  change (u j*D j i*c i)*Y j i=u j*(D j i*Y j i*c i)
  ring

/-- The source's support formula uses the sSup of precisely the Euclidean
unit ball in the input, with no dimension or sign restriction on D. -/
theorem schur_support_nuclear (D : Mat s r) (u : Vec s) :
    sSup ((fun z : Vec s => ∑ j,u j*z j) '' schurBody D) =
    sSup ((fun c : Space r => nuclear (weighted D u c).toEuclideanLin) '' {c | ‖c‖≤1}) := by
  let G := fun z : Vec s => ∑ j,u j*z j
  let V := fun c : Space r => nuclear (weighted D u c).toEuclideanLin
  let Q := {c : Space r | ‖c‖≤1}
  let L := G '' schurBody D
  let N := V '' Q
  have witness (c : Space r) (hc : c∈Q) : V c ∈ L := by
    obtain ⟨Y,hY,ey⟩ := (trace_duality (weighted D u c).toEuclideanLin).1
    let W : Mat s r := Matrix.toEuclideanLin.symm Y
    have w : W.toEuclideanLin=Y := Matrix.toEuclideanLin.apply_symm_apply _
    refine ⟨(D.hadamard W) *ᵥ c.ofLp,⟨W,c,w ▸ hY,hc,rfl⟩,?_⟩
    exact (pairing_weighted D W u c).symm.trans (w ▸ ey)
  have nl : N⊆L := by rintro _ ⟨c,hc,rfl⟩; exact witness c hc
  have ck : IsCompact (schurBody D) := by rw [schurBody_eq_factors]; exact factors_compact _ zero_le_one zero_le_one
  have bl : BddAbove L := ck.bddAbove_image (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).continuousOn
  have bn := bl.mono nl
  have nn : N.Nonempty := ⟨V 0,0,by simp [Q],rfl⟩
  apply le_antisymm _ (csSup_le_csSup bl nn nl)
  apply csSup_le (nn.mono nl)
  rintro z ⟨_,⟨Y,c,hY,hc,e⟩,rfl⟩
  subst e
  dsimp only [G]
  rw [←pairing_weighted]
  exact ((trace_duality (weighted D u c).toEuclideanLin).2 ⟨Y.toEuclideanLin,hY,rfl⟩).trans (le_csSup bn ⟨c,hc,rfl⟩)

theorem nuclear_uniform (D : Mat r r) (hr : 0<r) :
    nuclear D.toEuclideanLin/r ≤ ‖schurMultiplier D‖ := by
  let u : Space r := WithLp.toLp 2 (fun _ => 1)
  have un : ‖u‖^2=(r:ℝ) := by rw [EuclideanSpace.real_norm_sq_eq]; simp [u]
  obtain ⟨Y,hy,ey⟩ := (trace_duality D.toEuclideanLin).1
  let W : Mat r r := Matrix.toEuclideanLin.symm Y
  have eq : W.toEuclideanLin=Y := Matrix.toEuclideanLin.apply_symm_apply _
  have hwn : ‖action W‖≤1 := by change ‖W.toEuclideanLin.toContinuousLinearMap‖≤1; rwa [eq]
  have h := (schurMultiplier D).le_opNorm (action W)
  rw [schur_action] at h
  have q := h.trans (mul_le_of_le_one_right (norm_nonneg _) hwn)
  have hu := (action (D.hadamard W)).le_opNorm u
  have test := (real_inner_le_norm u (action (D.hadamard W) u)).trans
    (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right q (norm_nonneg u))) (norm_nonneg u))
  have e : ⟪u,action (D.hadamard W) u⟫=nuclear D.toEuclideanLin := by
    rw [←ey,←eq,pairing_entries,EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,action,dotProduct,mulVec,Matrix.hadamard_apply]
  rw [e] at test
  apply (div_le_iff₀ (by exact_mod_cast hr : (0:ℝ)<r)).mpr
  rw [←un]
  nlinarith only [test]

theorem triangular_nuclear_test (n : ℕ) (hn : 0<n) :
    Sylvester.harmonicSum n/π≤nuclear (TriangularLower.mask n).toEuclideanLin/n ∧
    nuclear (TriangularLower.mask n).toEuclideanLin/n≤‖schurMultiplier (TriangularLower.mask n)‖ :=
  ⟨(TriangularModes.nuclear_lower hn).1.trans (TriangularModes.nuclear_lower hn).2,nuclear_uniform _ hn⟩
end Paper.NuclearDual
