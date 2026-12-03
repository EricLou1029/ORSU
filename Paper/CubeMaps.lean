import Paper.CubeNet
import Paper.Ellipsoid

/-! The normalized observation and target of the cube-image construction. -/
noncomputable section
namespace Paper.CubeRecovery
open ScalarPrice Set
open scoped RealInnerProductSpace
variable {d s : ℕ}

def analysisMap (u : Fin d → Space s) : Space s →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => ⟪u i,x⟫)
      map_add' := fun x y => by ext i; exact inner_add_right ..
      map_smul' := fun a x => by ext i; exact real_inner_smul_right .. }

theorem analysisMap_injective (u : Fin d → Space s) {θ : ℝ} (hθ : 0<θ)
    (net : ∀ v, ∃ j, θ*‖v‖≤⟪u j,v⟫) : Function.Injective (analysisMap u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨j,hj⟩ := net x
  have h0 : ⟪u j,x⟫=0 := congrArg (fun z : Space d => z j) hx
  exact norm_le_zero_iff.mp ((mul_le_mul_iff_right₀ hθ).mp (by simpa [h0] using hj))

/-- Orthogonal projection onto the complement of the range, expressed in the
required d-s coordinates, and the Moore–Penrose left inverse. -/
theorem projective_coordinates (U : Space s →L[ℝ] Space d) (inj : Function.Injective U) :
    ∃ P : Space d →L[ℝ] Space (d-s), ∃ V : Space d →L[ℝ] Space s,
      Function.Surjective P ∧ ‖P‖≤1 ∧ (∀ x, P (U x)=0) ∧
      (∀ x, V (U x)=x) ∧ ∀ z, ‖z-U (V z)‖=‖P z‖ := by
  let A := U.toLinearMap.range
  have dim : Module.finrank ℝ Aᗮ=d-s := by
    have hsum := A.finrank_add_finrank_orthogonal
    have dk : Module.finrank ℝ A=s := by simpa [A] using LinearMap.finrank_range_of_inj (f:=U.toLinearMap) inj
    rw [dk] at hsum; simp at hsum; omega
  let B := (stdOrthonormalBasis ℝ Aᗮ).reindex (finCongr dim)
  let P := B.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp Aᗮ.orthogonalProjectionOnto
  refine ⟨P,Ellipsoid.pinv U,?_,?_,?_,?_,?_⟩
  · intro y
    refine ⟨(B.repr.symm y).val,?_⟩
    simp [P,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · apply P.opNorm_le_bound zero_le_one
    intro z
    change ‖B.repr (Aᗮ.orthogonalProjectionOnto z)‖≤1*‖z‖
    rw [B.repr.norm_map,one_mul]
    exact Aᗮ.norm_orthogonalProjectionOnto_apply_le z
  · intro x
    have hx := Submodule.starProjection_eq_self_iff.mpr (show U x∈A from ⟨x,rfl⟩)
    have hp : Aᗮ.orthogonalProjectionOnto (U x)=0 := Subtype.ext (by
      change Aᗮ.starProjection (U x)=0; rw [Submodule.starProjection_orthogonal_val,hx,sub_self])
    simp [P,hp]
  · intro x
    apply inj
    rw [Ellipsoid.apply_pinv,Submodule.starProjection_eq_self_iff.mpr (show U x∈A from ⟨x,rfl⟩)]
  · intro z
    rw [Ellipsoid.apply_pinv]
    change ‖z-A.starProjection z‖=‖B.repr (Aᗮ.orthogonalProjectionOnto z)‖
    rw [B.repr.norm_map,Submodule.orthogonalProjectionOnto_orthogonal]; rfl

theorem cube_map_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] Space d) {K : Set E} {c : ℝ} (hc : 0<c)
    (inside : ∀ z : Space d, (∀ i, |z i|≤c) → z∈Q '' K) : Function.Surjective Q := by
  intro z
  let a := c/(1+‖z‖)
  have pos : 0<a := by dsimp [a]; positivity
  obtain ⟨x,_,hx⟩ := inside (a • z) (by
    intro i; change |a*z i|≤c
    rw [abs_mul,abs_of_pos pos]
    have h : |z i|≤‖z‖ := PiLp.norm_apply_le z i
    calc _ ≤ a*(1+‖z‖) := mul_le_mul_of_nonneg_left (by linarith) pos.le
         _ = c := by dsimp [a]; field_simp)
  exact ⟨a⁻¹ • x,by simp [hx,smul_smul,pos.ne']⟩

end Paper.CubeRecovery
