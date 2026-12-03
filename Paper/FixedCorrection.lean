import Paper.FixedLimits

/-! Finite-radius, exact-tail rank-one corrections in Appendix J. -/
noncomputable section
namespace Paper.FixedExperiment
open Set ScalarPrice PaperGeometry LocalGraph
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (c : Geometry E F)
theorem scale_residual (X : E →L[ℝ] F) (r : ℝ) :
    LocalGraph.residual c.H c.L (r • X)=r • LocalGraph.residual c.H c.L X := by
  ext y; simp [LocalGraph.residual,smul_sub]

theorem boundary_representation (nonempty : ∃ a : E, ‖a‖=c.M) {z : F} (hz : z∈tailSet c) :
    ∃ a : E, ∃ X∈operatorBall c, ‖a‖=c.M ∧ X a=z := by
  obtain ⟨u,um,X,rx,rfl⟩ := hz
  by_cases h0 : u=0
  · obtain ⟨a,un⟩ := nonempty
    exact ⟨a,0,by simp [operatorBall,LocalGraph.residual],un,by simp [h0]⟩
  have np : 0<‖u‖ := norm_pos_iff.mpr h0
  have mp := c.amplitude_pos
  let t := ‖u‖/c.M
  have tp : 0<t := div_pos np mp
  have tu : t≤1 := (div_le_one mp).mpr um
  refine ⟨t⁻¹ • u,t • X,?_,?_,?_⟩
  · change ‖residual c.H c.L (t • X)‖≤1
    rw [scale_residual c,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    simpa using mul_le_mul tu rx (norm_nonneg _) zero_le_one
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp)]
    dsimp [t]; field_simp
  · change t • X (t⁻¹ • u)=X u; rw [map_smul,smul_inv_smul₀ tp.ne']

/-- Preserving X a after the head has been moved, at unit Sylvester cost. -/
theorem correct_graph {κ d₀ : ℝ} (one : 1≤κ) (hp : 0≤d₀)
    (bound : ∀ Y : E →L[ℝ] F, ‖residual c.H c.L Y‖≤κ*c.gap*‖Y‖)
    {X : E →L[ℝ] F} (rx : X∈operatorBall c) {a u : E} (hm : ‖a‖=c.M)
    (shift : ‖u‖≤c.M*d₀) :
    ∃ Y∈operatorBall c, Y ((1+κ*d₀) • a+u)=X a := by
  let L := 1+κ*d₀
  let b := L • a+u
  have mp := c.amplitude_pos
  have gp := c.gap_pos
  have kp := zero_lt_one.trans_le one
  have lp : 0<L := by dsimp [L]; positivity
  have d1 : d₀≤κ*d₀ := by simpa using mul_le_mul_of_nonneg_right one hp
  have bn : c.M≤‖b‖ := by
    have tri := norm_sub_le b u
    rw [show b-u=L • a by dsimp [b]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos lp,hm] at tri
    dsimp [L] at tri
    nlinarith only [tri,shift,mul_le_mul_of_nonneg_right d1 mp.le]
  have bp : 0<‖b‖ := mp.trans_le bn
  let R := (‖b‖^2)⁻¹ • InnerProductSpace.rankOne ℝ (X u) b
  have eval : R b=X u := by
    change (‖b‖^2)⁻¹ • (⟪b,b⟫ • X u)=X u
    rw [real_inner_self_eq_norm_sq,inv_smul_smul₀ (pow_ne_zero _ bp.ne')]
  have nr : ‖R‖≤d₀/c.gap := by
    have xu := (X.le_opNorm u).trans (mul_le_mul (operator_norm c rx) shift (norm_nonneg _) (by positivity [c.gap_pos]))
    have eq : ‖R‖=‖X u‖/‖b‖ := by
      dsimp [R]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sq_pos_of_pos bp)),InnerProductSpace.norm_rankOne]
      field_simp
    rw [eq,div_le_div_iff₀ bp gp]
    have xc : ‖X u‖*c.gap≤c.M*d₀ := (le_div_iff₀ gp).mp (xu.trans_eq (by ring))
    exact xc.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right bn hp)
  have diff : residual c.H c.L (X-R)=residual c.H c.L X-residual c.H c.L R := by
    ext x; change (X (c.H x)-R (c.H x))-c.L (X x-R x)=(X (c.H x)-c.L (X x))-(R (c.H x)-c.L (R x))
    rw [map_sub]; abel
  refine ⟨L⁻¹ • (X-R),?_,?_⟩
  · change ‖residual c.H c.L (L⁻¹ • (X-R))‖≤1
    rw [scale_residual c,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lp),←div_eq_inv_mul,div_le_one lp,diff]
    have cap := (bound R).trans (mul_le_mul_of_nonneg_left nr (mul_nonneg kp.le gp.le))
    have rc : ‖residual c.H c.L R‖≤κ*d₀ := cap.trans_eq (by field_simp)
    apply (norm_sub_le _ _).trans
    change ‖residual c.H c.L X‖+‖residual c.H c.L R‖≤1+κ*d₀
    exact add_le_add rx rc
  · change L⁻¹ • (X b-R b)=X a
    rw [eval,show X b=L • X a+X u by dsimp [b]; rw [map_add,map_smul],add_sub_cancel_right,inv_smul_smul₀ lp.ne']
end Paper.FixedExperiment
