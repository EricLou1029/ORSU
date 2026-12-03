import Paper.CubeTrace
import Paper.Jung

/-! Finite-noise estimates for the cube-image experiment of Proposition 11.1. -/
noncomputable section
namespace Paper.CubeRecovery
open ScalarPrice VectorRisk Set Metric Finset
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {d s : ℕ}

def cube (d : ℕ) (c : ℝ) : Set (Space d) := {x | ∀ i, |x i|≤c}

private theorem basis_sum (x : Space d) :
    ∑ i, x i • EuclideanSpace.basisFun (Fin d) ℝ i = x := by
  simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x

omit [FiniteDimensional ℝ E] [MeasurableSpace F] [BorelSpace F] in
theorem cube_linear_risk_lower {K : Set E} (compact : IsCompact K) (hs : 0<s)
    (Q : E →L[ℝ] Space d) (U : Space s →L[ℝ] Space d) (V : Space d →L[ℝ] Space s)
    (P : Space d →L[ℝ] F) (u : Fin d → Space s) (hu : ∀ j, ‖u j‖≤1)
    (entry : ∀ x j, U x j=⟪u j,x⟫) (inv : ∀ x, V (U x)=x) (null : ∀ x, P (U x)=0)
    {a b c ε : ℝ} (hb : 0<b) (hc : 0<c) (he : 0≤ε) (inside : cube d c ⊆ Q '' K) :
    c*sphericalConstant s/b ≤ VectorRisk.linearRisk K (a⁻¹ • P.comp Q) (b⁻¹ • V.comp Q) ε := by
  let O := a⁻¹ • P.comp Q
  let T := b⁻¹ • V.comp Q
  have hn : K.Nonempty := by
    obtain ⟨x,hx,_⟩ := inside (show (0:Space d) ∈ cube d c by simpa [cube] using fun _ : Fin d => hc.le)
    exact ⟨x,hx⟩
  obtain ⟨L,hL⟩ := linearRisk_attained (O:=O) (T:=T) compact hn he
  let R := VectorRisk.linearRisk K O T ε
  let W := V - b • L.comp (a⁻¹ • P)
  let f (j : Fin d) := W (EuclideanSpace.basisFun (Fin d) ℝ j)
  have decomp (z : Space d) : ∑ j, z j • f j=W z := by
    simp only [f,← map_smul,← map_sum,basis_sum]
  have left (x) : ∑ j, ⟪u j,x⟫ • f j=x := by
    simp_rw [←entry]; rw [decomp]
    simp [W,inv,null]
  have point (x) : W (Q x) = b • (T x - L (O x)) := by
    simp [W,T,O,smul_sub,smul_smul,hb.ne']
  have sharp : sphericalConstant s ≤ b*R/c := by
    apply cube_left_inverse hs u f hu left
    intro coeff bound
    let z : Space d := WithLp.toLp 2 coeff
    have cs : c • z ∈ cube d c := by
      intro i; change |c * coeff i| ≤ c
      rw [abs_mul,abs_of_pos hc]; simpa using mul_le_mul_of_nonneg_left (bound i) hc.le
    obtain ⟨x,hx,hQ⟩ := inside cs
    have est := hL.2 x hx 0 (by simpa using he)
    rw [add_zero,norm_sub_rev] at est
    have eq := point x
    rw [hQ,map_smul] at eq
    have nn := congrArg norm eq
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hc,abs_of_pos hb] at nn
    change ‖∑ j, z j • f j‖ ≤ _
    rw [decomp,le_div_iff₀ hc,mul_comm _ c,nn]
    exact mul_le_mul_of_nonneg_left est hb.le
  apply (div_le_iff₀ hb).mpr
  have cmp := (le_div_iff₀ hc).mp sharp
  simpa [mul_comm] using cmp

omit [FiniteDimensional ℝ E] in
theorem cube_risk_upper {K : Set E} (compact : IsCompact K) (hn : K.Nonempty)
    (Q : E →L[ℝ] Space d) (U : Space s →L[ℝ] Space d) (V : Space d →L[ℝ] Space s)
    (P : Space d →L[ℝ] F) {θ a b ε : ℝ} (hθ : 0<θ) (ha : 0<a) (hb : 0<b) (he : 0≤ε)
    (outside : Q '' K ⊆ cube d 1)
    (net : ∀ v, ∃ j, θ*‖v‖ ≤ U v j) (residual : ∀ z, ‖z-U (V z)‖=‖P z‖) :
    VectorRisk.risk K (a⁻¹ • P.comp Q) (b⁻¹ • V.comp Q) ε ≤
      Real.sqrt ((s:ℝ)/(2*(s+1:ℝ))) * (2*(1+a*ε)/(b*θ)) := by
  let O := a⁻¹ • P.comp Q
  let T := b⁻¹ • V.comp Q
  let D := 2*(1+a*ε)/(b*θ)
  rw [risk_eq_sup_fiberRadius compact hn O T he]
  apply csSup_le
  · obtain ⟨x,hx⟩ := hn
    exact ⟨_,O x,⟨T x,x,⟨hx,by simpa using he⟩,rfl⟩,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  have hcomp : IsCompact (fiber K O T ε y) :=
    (compact.inter_right (isClosed_le (continuous_const.sub O.continuous).norm continuous_const)).image T.continuous
  have diam (t : Space s) (ht : t∈fiber K O T ε y) (v : Space s) (hv : v∈fiber K O T ε y) : ‖t-v‖≤D := by
    obtain ⟨x,⟨hx,dx⟩,rfl⟩ := ht
    obtain ⟨w,⟨hw,dw⟩,rfl⟩ := hv
    let z := Q x - Q w
    have oz : ‖P z‖ ≤ a*(2*ε) := by
      have diff : P z = a • (O x-O w) := by simp [z,O,smul_sub,smul_smul,ha.ne']
      rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      apply mul_le_mul_of_nonneg_left _ ha.le
      have tri := norm_sub_le_norm_sub_add_norm_sub (O x) y (O w)
      rw [norm_sub_rev (O x) y] at tri; linarith
    have tz : T x-T w = b⁻¹ • V z := by simp [T,z,smul_sub]
    obtain ⟨j,hj⟩ := net (V z)
    have xj := outside (⟨x,hx,rfl⟩ : Q x∈Q '' K) j
    have wj := outside (⟨w,hw,rfl⟩ : Q w∈Q '' K) j
    have coord : |(z-U (V z)) j| ≤ ‖z-U (V z)‖ :=
      PiLp.norm_apply_le (z-U (V z)) j
    rw [residual] at coord
    change |((Q x) j-(Q w) j) - (U (V z)) j| ≤ _ at coord
    have hh : θ*‖V z‖ ≤ 2+a*(2*ε) := by
      linarith [(abs_le.mp xj).2,(abs_le.mp wj).1,(abs_le.mp (coord.trans oz)).1]
    rw [tz,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb)]
    change _ ≤ 2*(1+a*ε)/(b*θ)
    rw [le_div_iff₀ (mul_pos hb hθ)]
    calc _ = θ*‖V z‖ := by field_simp
         _ ≤ _ := by linarith
  simpa [D] using jung_fiber_radius hcomp hy (D:=D) (by dsimp [D]; positivity) diam

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace F] in
theorem cube_risk_pos {K : Set E} (compact : IsCompact K) (hs : 0<s)
    (Q : E →L[ℝ] Space d) (U : Space s →L[ℝ] Space d) (V : Space d →L[ℝ] Space s)
    (P : Space d →L[ℝ] F) (u : Fin d → Space s) (hu : ∀ j, ‖u j‖≤1)
    (entry : ∀ x j, U x j=⟪u j,x⟫) (inv : ∀ x, V (U x)=x) (null : ∀ x, P (U x)=0)
    {a b c ε : ℝ} (hb : 0<b) (hc : 0<c) (he : 0≤ε) (inside : cube d c ⊆ Q '' K) :
    c/b ≤ VectorRisk.risk K (a⁻¹ • P.comp Q) (b⁻¹ • V.comp Q) ε := by
  let v := EuclideanSpace.basisFun (Fin s) ℝ ⟨0,hs⟩
  have nv : ‖v‖=1 := (EuclideanSpace.basisFun (Fin s) ℝ).orthonormal.norm_eq_one _
  let z := c • U v
  have cz : z∈cube d c := by
    intro j; change |c*U v j|≤c; rw [abs_mul,abs_of_pos hc,entry]
    have hj := abs_real_inner_le_norm (u j) v
    rw [nv,mul_one] at hj
    simpa using mul_le_mul_of_nonneg_left (hj.trans (hu j)) hc.le
  obtain ⟨x,hx,hqx⟩ := inside cz
  obtain ⟨w,hw,hqw⟩ := inside (show -z∈cube d c from fun i => by simpa using cz i)
  let h := (2:ℝ)⁻¹ • (x-w)
  have qh : Q h=z := by simp [h,hqx,hqw,sub_neg_eq_add,←two_smul ℝ,smul_smul]
  have oh : (a⁻¹ • P.comp Q) h=0 := by simp [qh,z,null]
  have th : ‖(b⁻¹ • V.comp Q) h‖=c/b := by
    simp [qh,z,inv,norm_smul,nv,abs_of_pos hc,abs_of_pos hb,div_eq_inv_mul]
  rw [←th]
  apply ambiguity_le_vector_risk compact _ _ (h:=h) ⟨x,hx,w,hw,rfl⟩
  simpa [oh] using he

end Paper.CubeRecovery
