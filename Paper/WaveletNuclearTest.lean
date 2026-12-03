import Paper.SchurNuclearSupport

/-! The omitted mesh endpoint in the Appendix H nuclear test. -/
noncomputable section
namespace Paper.NuclearDual
open Set Finset Matrix ScalarPrice ExactLifts JointOuter Real
open scoped RealInnerProductSpace
variable {r s : ℕ}

def zeroColumn (D : Mat s r) : Mat s (r+1) := fun j => Fin.lastCases 0 (D j)

private theorem dual_matrix (D : Mat s r) :
    IsGreatest ((fun W : Mat s r => ∑ j, ∑ i,D j i*W j i) '' {W | contraction W 1}) (nuclear D.toEuclideanLin) := by
  obtain ⟨⟨Y,hy,eq⟩,ub⟩ := trace_duality D.toEuclideanLin
  let W : Mat s r := Matrix.toEuclideanLin.symm Y
  have e : W.toEuclideanLin=Y := Matrix.toEuclideanLin.apply_symm_apply _
  refine ⟨⟨W,(contraction_iff_opNorm _ zero_le_one).mpr (show ‖W.toEuclideanLin.toContinuousLinearMap‖≤1 from e ▸ hy),?_⟩,?_⟩
  · simpa only [←pairing_entries,e] using eq
  · rintro _ ⟨Z,hZ,rfl⟩
    change (∑ j,∑ i,D j i*Z j i)≤nuclear D.toEuclideanLin
    rw [←pairing_entries D Z]
    exact ub ⟨Z.toEuclideanLin,(contraction_iff_opNorm _ zero_le_one).mp hZ,rfl⟩

private theorem pad_dual (D W : Mat s r) (hW : contraction W 1) :
    contraction (zeroColumn W) 1 ∧
    (∑ j, ∑ i,zeroColumn D j i*zeroColumn W j i)=(∑ j,∑ i,D j i*W j i) := by
  constructor
  · intro x
    let y : Vec r := fun i=>x i.castSucc
    have act : (zeroColumn W)*ᵥx=W*ᵥy := by
      funext j
      simp [mulVec,dotProduct,zeroColumn,Fin.sum_univ_castSucc,y]
    rw [act,Fin.sum_univ_castSucc]
    have h := hW y; simp only [one_pow,one_mul] at h ⊢
    exact h.trans (le_add_of_nonneg_right (sq_nonneg _))
  · apply sum_congr rfl; intro j _
    simp [Fin.sum_univ_castSucc,zeroColumn]

private theorem trim_dual (D : Mat s r) (W : Mat s (r+1)) (hW : contraction W 1) :
    let Y : Mat s r := fun j i=>W j i.castSucc
    contraction Y 1 ∧ (∑ j,∑ i, zeroColumn D j i*W j i)=(∑ j,∑ i,D j i*Y j i) := by
  intro Y; constructor
  · intro x
    let y : Vec (r+1) := Fin.lastCases 0 x
    have act : W*ᵥy=Y*ᵥx := by funext j; simp [y,Y,mulVec,dotProduct,Fin.sum_univ_castSucc]
    have h := hW y
    simpa only [act,Fin.sum_univ_castSucc,y,Fin.lastCases_castSucc,Fin.lastCases_last,show (0:ℝ)^2=0 by norm_num,add_zero] using h
  · apply sum_congr rfl; intro j _
    simp [Fin.sum_univ_castSucc,zeroColumn,Y]

theorem nuclear_zero_column (D : Mat s r) :
    nuclear (zeroColumn D).toEuclideanLin=nuclear D.toEuclideanLin := by
  obtain ⟨⟨Y,hY,ey⟩,ub⟩ := dual_matrix D
  obtain ⟨⟨W,hW,ew⟩,up⟩ := dual_matrix (zeroColumn D)
  have trim := trim_dual D W hW
  have pad := pad_dual D Y hY
  exact le_antisymm (ub ⟨_,trim.1,trim.2.symm.trans ew⟩) (up ⟨_,pad.1,pad.2.trans ey⟩)

/-- The matrix of integration of normalized cell indicators up to grid endpoint y.
Its n+1st column vanishes. -/
def meshIntegration (n : ℕ) (u : Vec n) : Mat n (n+1) :=
  zeroColumn (weighted (TriangularLower.mask n) u (WithLp.toLp 2 (fun _ => (√(n+1:ℝ))⁻¹)))

theorem mesh_nuclear_test (n : ℕ) (u : Vec n) :
    nuclear (meshIntegration n u).toEuclideanLin ≤
      sSup ((fun z : Vec n => ∑ j,u j*z j) '' schurBody (TriangularLower.mask n)) := by
  let c : Space n := WithLp.toLp 2 (fun _ => (√(n+1:ℝ))⁻¹)
  have hn : 0<(n:ℝ)+1 := by positivity
  have hc : ‖c‖≤1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [c,inv_pow,Real.sq_sqrt hn.le,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_pow]
    rw [←div_eq_mul_inv,div_le_one hn]; linarith
  let D := TriangularLower.mask n
  let V := weighted D u c
  obtain ⟨⟨W,hW,ew⟩,_⟩ := dual_matrix V
  have nw := (contraction_iff_opNorm _ zero_le_one).mp hW
  have e := pairing_weighted D W u c
  rw [pairing_entries] at e
  rw [meshIntegration,nuclear_zero_column,←ew]
  change (∑ j,∑ i,weighted D u c j i * W j i) ≤ _
  rw [e]
  have hz : (D.hadamard W)*ᵥc.ofLp∈schurBody D := ⟨W,c,nw,hc,rfl⟩
  apply le_csSup (s:=(fun z : Vec n => ∑ j,u j*z j) '' schurBody D) _ ⟨_,hz,rfl⟩
  have ck : IsCompact (schurBody D) := by rw [schurBody_eq_factors]; exact factors_compact _ zero_le_one zero_le_one
  exact ck.bddAbove_image (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).continuousOn
end Paper.NuclearDual
