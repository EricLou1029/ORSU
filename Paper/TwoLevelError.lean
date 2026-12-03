import Paper.TwoLevelDecoder
import Paper.VectorRisk

/-! The least-squares and zero rules with their explicit uniform errors. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def secondRadius (M d ε s : ℝ) :=
  Real.sqrt (M^2*d^2+2*M*d*ε*Real.sqrt (1-s^2)+ε^2)/s

theorem radius_sq {M d ε s : ℝ} (hM : 0≤M) (hd : 0≤d) (hε : 0≤ε) (hs : 0<s) (hs1 : s≤1) :
    (secondRadius M d ε s)^2=(M*d)^2+((Real.sqrt (1-s^2)*(M*d)+ε)/s)^2 := by
  let c := Real.sqrt (1-s^2)
  have cs : c^2=1-s^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0≤1+s by linarith)])
  unfold secondRadius
  rw [div_pow,Real.sq_sqrt (by positivity),div_pow]
  change (_+2*M*d*ε*c+_)/_= _+((c*(M*d)+ε)^2)/_
  field_simp; linear_combination -(M*d)^2*cs

theorem least_squares_bounds (V : Submodule ℝ E) (O : E →L[ℝ] F) (rows : ∀ y,O (O.adjoint y)=y)
    {K : Set E} {M d ε s : ℝ} (hM : 0≤M) (hd : 0≤d) (hε : 0≤ε) (hs : 0<s) (hs1 : s≤1)
    (floor : ∀ v : V,s*‖v‖≤‖restricted V O v‖) (cap : ∀ x∈K,‖Vᗮ.starProjection x‖≤M*d) :
    VectorRisk.bounds K O (ContinuousLinearMap.id ℝ E) ε (lsDecoder V O) (secondRadius M d ε s) := by
  let B := restricted V O
  let D := Ellipsoid.pinv B
  let c := Real.sqrt (1-s^2)
  have cp : 0≤c := Real.sqrt_nonneg _
  obtain ⟨left,nd⟩ := ls_identity V O hs floor
  have tail := tail_amplification V O rows hs hs1 floor
  have rad : 0≤secondRadius M d ε s := div_nonneg (Real.sqrt_nonneg _) hs.le
  refine ⟨rad,?_⟩; intro x hx e he
  let v := V.orthogonalProjectionOnto x
  let z := Vᗮ.starProjection x
  have zv : z∈Vᗮ := (Vᗮ.orthogonalProjectionOnto x).property
  have split : (v:E)+z=x := V.starProjection_add_starProjection_orthogonal _
  let w := D (O z)+D e
  have err : lsDecoder V O (O x+e)-x=(w:E)-z := by
    have hdv : D (O (v:E))=v := left v
    change (D (O x+e):E)-x=_
    conv_lhs => rw [←split,map_add,map_add,map_add,hdv]
    change (v:E)+(D (O z):E)+(D e:E)-((v:E)+z)=(D (O z):E)+(D e:E)-z; abel
  have cz : ‖z‖≤M*d := cap _ hx
  have rw0 : ‖w‖≤(c*(M*d)+ε)/s := by
    have q := (D.comp (O.comp Vᗮ.starProjection)).le_opNorm z
    change ‖D (O (Vᗮ.starProjection z))‖≤_ at q
    rw [Submodule.starProjection_eq_self_iff.mpr zv] at q
    have one := q.trans (mul_le_mul tail cz (norm_nonneg _) (div_nonneg cp hs.le))
    have two := (D.le_opNorm e).trans (mul_le_mul nd he (norm_nonneg _) (inv_nonneg.mpr hs.le))
    apply (norm_add_le _ _).trans ((add_le_add one two).trans_eq _)
    dsimp only [c]; ring
  apply le_of_sq_le_sq _ rad
  rw [radius_sq hM hd hε hs hs1]
  change ‖lsDecoder V O (O x+e)-x‖^2≤_
  rw [err,norm_sub_sq_real,(V.mem_orthogonal _).mp zv _ w.property]
  change ‖w‖^2-2*0+‖z‖^2≤_
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) rw0 2,pow_le_pow_left₀ (norm_nonneg _) cz 2]
end Paper.TwoLevel
