import Paper.TwoLevelAngles
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The sharp two-level angle bound on every invariant leading space. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem reflection_tail (V : Submodule ℝ E) (u : E) :
    V.reflection u=u-(2:ℝ) • Vᗮ.starProjection u := by
  rw [←neg_neg (V.reflection u),←Submodule.reflection_orthogonal_apply,Submodule.reflection_apply]
  rw [two_smul,two_smul]; abel

/-- Compress the nominal reflection to an invariant leading space. Its smallest
eigenvalue is positive because the shifted perturbed covariance is positive
there and its distance from the nominal reflection is strictly below g/2. -/
theorem invariant_angle (V S : Submodule ℝ E) (B : E →L[ℝ] E)
    {δ g : ℝ} (hδ : 0≤δ) (hg : 2*δ<g)
    (hS : ∀ u : S,B u∈S) (hpos : ∀ u : S,‖u‖=1 → 0<⟪B u,(u:E)⟫)
    (res : ∀ u : E, ‖B u-(g/2) • V.reflection u‖≤δ*‖u‖)
    (x : S) : ‖Vᗮ.starProjection x‖≤sine δ g*‖x‖ := by
  let Q := Vᗮ.starProjection
  let Z := S.orthogonalProjectionOnto.comp (Q.comp S.subtypeL)
  have pairing (u t : S) : ⟪Z u,t⟫=⟪Q u,(t:E)⟫ := S.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
  have sym : Z.toLinearMap.IsSymmetric := by
    intro u v
    change ⟪Z u,v⟫=⟪u,Z v⟫
    calc ⟪Z u,v⟫ = ⟪Q u,(v:E)⟫ := pairing _ _
         _ = ⟪(u:E),Q v⟫ := Vᗮ.starProjection_isSymmetric _ _
         _ = ⟪u,Z v⟫ := (S.inner_orthogonalProjectionOnto_eq_of_mem_left _ _).symm
  let m := Module.finrank ℝ S
  let e := sym.eigenvectorBasis (n:=m) rfl
  let lam := sym.eigenvalues (n:=m) rfl
  have eig (i : Fin m) : Z (e i)=lam i • e i := sym.apply_eigenvectorBasis rfl i
  have ub (i : Fin m) : lam i≤(sine δ g)^2 := by
    let u := e i
    let b := B (u:E)
    let h := ⟪b,(u:E)⟫
    have un : ‖u‖=1 := e.orthonormal.norm_eq_one _
    have un' : ‖(u:E)‖=1 := un
    have hp : 0<h := hpos u un
    have he : ⟪Q (u:E),b⟫=lam i*h := by
      let y : S := ⟨b,hS u⟩
      change ⟪Q (u:E),(y:E)⟫=_
      rw [←pairing,eig,real_inner_smul_left]
      change _*⟪(u:E),b⟫=_; rw [real_inner_comm]
    have hr : ⟪b,V.reflection (u:E)⟫=(1-2*lam i)*h := by
      rw [reflection_tail,inner_sub_right,real_inner_smul_right,real_inner_comm (Vᗮ.starProjection u) b]
      change h-2*⟪Q (u:E),b⟫=_; rw [he]; ring
    have posg : 0<g := by linarith
    have hle : h≤‖b‖ := by simpa only [un',mul_one] using real_inner_le_norm b (u:E)
    have rr := pow_le_pow_left₀ (norm_nonneg _) (res (u:E)) 2
    change ‖b-(g/2) • V.reflection (u:E)‖^2≤(δ*‖(u:E)‖)^2 at rr
    rw [norm_sub_sq_real,real_inner_smul_right,hr,norm_smul,Real.norm_eq_abs,
      abs_of_pos (half_pos posg),LinearIsometryEquiv.norm_map,un',mul_one,mul_one] at rr
    have qq := acute_of_compression hδ hg hp (q:=1-2*lam i) (by
      nlinarith only [rr,pow_le_pow_left₀ hp.le hle 2])
    linarith
  have diag : ⟪Z x,x⟫=∑ i : Fin m,lam i*⟪e i,x⟫^2 := by
    rw [←e.sum_inner_mul_inner (Z x) x]
    apply Finset.sum_congr rfl; intro i _
    have eq : ⟪Z x,e i⟫=lam i*⟪e i,x⟫ := by
      calc ⟪Z x,e i⟫ = ⟪x,Z (e i)⟫ := sym _ _
           _ = ⟪Z (e i),x⟫ := real_inner_comm .. 
           _ = _ := by rw [eig,real_inner_smul_left]
    rw [eq]; ring
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (ub i) (sq_nonneg ⟪e i,x⟫))
  rw [←diag,←Finset.mul_sum,e.sum_sq_inner_right,pairing] at bound
  have eq : ⟪Q x,(x:E)⟫=‖Q x‖^2 := Vᗮ.re_inner_starProjection_eq_normSq _
  rw [eq] at bound
  have d0 := (half_angle hδ hg).1
  apply le_of_sq_le_sq _ (mul_nonneg d0 (norm_nonneg _))
  rwa [mul_pow]
end Paper.TwoLevel
