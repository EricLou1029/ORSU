import Paper.UniformComparison

/-! Appendix B, arbitrary positive weights and the spectral refinement. -/
noncomputable section
namespace Paper
open Set ScalarPrice Real
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

def weightedFactor (B c : ℝ) := 2*sqrt ((1+c*B^2)*(1+1/(3*c)))

theorem weightedFactor_minimum {B : ℝ} (hp : 0<B) :
    weightedFactor B ((sqrt 3*B)⁻¹)=2+2*B/sqrt 3 ∧
    IsLeast (weightedFactor B '' Ioi 0) (2+2*B/sqrt 3) := by
  have s : 0<sqrt 3 := by positivity
  have ss : (sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have eq : (sqrt 3*B)⁻¹*B^2=B/sqrt 3 := by field_simp
  have eq' : 1/(3*(sqrt 3*B)⁻¹)=B/sqrt 3 := by field_simp; exact ss
  have atOpt : weightedFactor B ((sqrt 3*B)⁻¹)=2+2*B/sqrt 3 := by
    rw [weightedFactor,eq,eq',←sq,Real.sqrt_sq (by positivity)]; ring
  refine ⟨atOpt,⟨_,inv_pos.mpr (mul_pos s hp),atOpt⟩,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  change 0<c at hc
  rw [weightedFactor,show 2+2*B/sqrt 3=2*(1+B/sqrt 3) by ring]
  gcongr
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  field_simp
  rw [add_sq,ss]
  have z := sq_nonneg (sqrt 3*c*B-1)
  rw [sub_sq,mul_pow,mul_pow,ss] at z
  nlinarith only [z]

private theorem norm_budget {u t c : ℝ} (hc : 0<c) :
    (u+t/sqrt 3)^2 ≤ (1+1/(3*c))*(u^2+c*t^2) := by
  let q := (sqrt 3*sqrt c)⁻¹
  let w := sqrt c*t
  have s : 0<sqrt 3 := by positivity
  have k := Real.sqrt_pos.mpr hc
  have eq : q*w=t/sqrt 3 := by dsimp [q,w]; field_simp
  have q2 : q^2=1/(3*c) := by dsimp [q]; rw [inv_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hc.le]; simp
  have w2 : w^2=c*t^2 := by dsimp [w]; rw [mul_pow,Real.sq_sqrt hc.le]
  rw [←eq,←q2,←w2]
  nlinarith only [sq_nonneg (q*u-w)]

def weightedEllipsoid (D : Endom n) (B c δ M : ℝ) :=
  {x : Space n | ‖x‖^2 + c*(‖D x‖/δ)^2 ≤ M^2*(1+c*B^2)}

theorem weightedEllipsoid_minimizing (D : Endom n) {B δ M : ℝ} (bp : 0<B) :
    weightedEllipsoid D B (sqrt 3*B)⁻¹ δ M = recoveryEllipsoid D B δ M := by
  ext x
  have b : (sqrt 3*B)⁻¹*B^2=B/sqrt 3 := by field_simp
  unfold weightedEllipsoid recoveryEllipsoid
  simp only [mem_ofPred_eq,b]
  rw [show (sqrt 3*B)⁻¹*(‖D x‖/δ)^2=‖D x‖^2/(sqrt 3*B*δ^2) by ring]

private theorem weighted_sublevel (D : Endom n) {B c δ M : ℝ} (hc : 0<c) (hd : 0<δ) :
    weightedEllipsoid D B c δ M =
      {x | ⟪x,recoveryWeight D (sqrt 3*c)⁻¹ δ x⟫ ≤ (M*sqrt (1+c*B^2))^2} := by
  ext x
  change ‖x‖^2+c*(‖D x‖/δ)^2 ≤ M^2*(1+c*B^2) ↔ ⟪x,recoveryWeight D (sqrt 3*c)⁻¹ δ x⟫ ≤ (M*sqrt (1+c*B^2))^2
  rw [recoveryWeight_form,mul_pow,Real.sq_sqrt (by positivity)]
  have eq : ‖D x‖^2/(sqrt 3*(sqrt 3*c)⁻¹*δ^2)=c*(‖D x‖/δ)^2 := by field_simp
  rw [eq]

private theorem weighted_outer {D : Endom n} {x : Space n} {B c δ M : ℝ} (_hb : 0<B)
    (hc : 0<c) (hd : 0<δ) (_hm : 0<M) (hx : ‖x‖≤M) (hD : ‖D x‖≤B*δ*M) :
    x∈weightedEllipsoid D B c δ M := by
  have le : ‖D x‖/δ≤B*M := (div_le_iff₀ hd).mpr (by linarith only [hD])
  change ‖x‖^2+c*(‖D x‖/δ)^2 ≤ _
  calc _ ≤ M^2+c*(B*M)^2 := by gcongr
       _ = _ := by ring

private theorem weighted_inner (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    {B c δ M : ℝ} (hb : 0<B) (hc : 0<c) (hd : 0<δ) (hm : 0<M)
    {x : Space n} (hx : x∈weightedEllipsoid (spectralDeficit v a k) B c δ M) :
    (weightedFactor B c)⁻¹ • x ∈ halfDiff (covarianceClass A k δ M) := by
  let D := spectralDeficit v a k
  let C := weightedFactor B c
  have cp : 0<C := by dsimp [C,weightedFactor]; positivity
  have cs : C^2=4*((1+c*B^2)*(1+1/(3*c))) := by dsimp [C,weightedFactor]; rw [mul_pow,Real.sq_sqrt (by positivity)]; norm_num
  have b := norm_budget (u:=‖x‖) (t:=‖D x‖/δ) hc
  have h : ‖x‖^2+c*(‖D x‖/δ)^2≤M^2*(1+c*B^2) := hx
  have cost : 2*(‖x‖+(‖D x‖/δ)/sqrt 3)≤C*M := by
    apply le_of_sq_le_sq _ (mul_nonneg cp.le hm.le)
    rw [mul_pow,mul_pow,cs]
    nlinarith only [b.trans (mul_le_mul_of_nonneg_left h (by positivity))]
  apply realizable_differences hA hf k hd
  change 2*‖C⁻¹ • x‖+2/(sqrt 3*δ)*‖D (C⁻¹ • x)‖≤M
  rw [map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr cp)]
  calc _ = (2*(‖x‖+(‖D x‖/δ)/sqrt 3))/C := by ring
       _ ≤ M := (div_le_iff₀ cp).mpr (by linarith only [cost])

section
variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]

/-- The complete comparison for each weight c, with the refined coefficient or any larger B.
The minimum in the last estimate also includes the ambient amplitude ball. -/
theorem weighted_recovery_comparison (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    {B c δ M ε : ℝ} (hB : refinedBeta a k δ ≤ B) (hc : 0<c) (hd : 0<δ) (hm : 0<M) (he : 0≤ε)
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) :
    let K := covarianceClass A k δ M
    let E := weightedEllipsoid (spectralDeficit v a k) B c δ M
    let C := weightedFactor B c
    (∀ x ∈ E, C⁻¹ • x ∈ halfDiff K) ∧ halfDiff K⊆E ∧ K⊆E ∧
      C⁻¹*VectorRisk.risk E O T (C*ε) ≤ VectorRisk.risk K O T ε ∧
      VectorRisk.risk K O T ε ≤ min (VectorRisk.risk E O T ε)
        (VectorRisk.risk (Metric.closedBall 0 M) O T ε) ∧
      min (VectorRisk.risk E O T ε) (VectorRisk.risk (Metric.closedBall 0 M) O T ε) ≤ C*VectorRisk.risk K O T ε ∧
      (∀ L : F → G, VectorRisk.bounds E O T ε L (VectorRisk.risk E O T ε) →
        VectorRisk.bounds K O T ε L (C*VectorRisk.risk K O T ε)) ∧
      ∃ L : F →L[ℝ] G, VectorRisk.bounds E O T ε L (VectorRisk.risk E O T ε) ∧
        VectorRisk.bounds K O T ε L (C*VectorRisk.risk K O T ε) := by
  intro K E C
  let D := spectralDeficit v a k
  have bp := (refinedBeta_pos hf k δ).trans_le hB
  have inn := fun (x : Space n) (hx : x ∈ E) => weighted_inner hA hf k bp hc hd hm hx
  have aux (x : Space n) (hx : x ∈ K) : ‖D x‖≤B*δ*M := by
    apply (covariance_spectralDeficit_refined hA hf k hd.le hx).trans
    gcongr
    exact hx.1
  have out : K⊆E := fun x hx => weighted_outer bp hc hd hm hx.1 (aux x hx)
  have half : halfDiff K⊆E := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    apply weighted_outer bp hc hd hm
    · rw [norm_smul]; norm_num; linarith only [norm_sub_le x y,hx.1,hy.1]
    · change ‖D _‖≤_
      rw [map_smul,map_sub,norm_smul]; norm_num; linarith only [norm_sub_le (D x) (D y),aux x hx,aux y hy]
  let W := recoveryWeight D (sqrt 3*c)⁻¹ δ
  let R := M*sqrt (1+c*B^2)
  have eq : E={x | ⟪x,W x⟫≤R^2} := weighted_sublevel D hc hd
  have wp : W.IsPositive := recoveryWeight_positive _ (by positivity)
  have defn (x : Space n) (nx : x≠0) : 0<⟪x,W x⟫ := recoveryWeight_definite _ (by positivity) nx
  have rp : 0<R := by dsimp [R]; positivity
  have cp : 1≤C := by
    change 1≤2*sqrt _
    have b1 : 1≤1+c*B^2 := le_add_of_nonneg_right (by positivity)
    have b2 : 1≤1+1/(3*c) := le_add_of_nonneg_right (by positivity)
    have ge := one_le_mul_of_one_le_of_one_le b1 b2
    have := Real.sqrt_le_sqrt ge
    rw [Real.sqrt_one] at this
    linarith
  obtain ⟨x,hx,ho,hr⟩ := Ellipsoid.risk_eq_max W O T wp defn rp (mul_nonneg (zero_le_one.trans cp) he)
  have sharp : ∃ x∈E, ‖O x‖≤C*ε ∧ VectorRisk.risk E O T (C*ε)=‖T x‖ := eq ▸ ⟨x,hx,ho,hr⟩
  have compactE : IsCompact E := eq ▸ Quadratic.isCompact_sublevel W defn (R^2)
  obtain ⟨low,high,all⟩ := VectorRisk.recovery_transfer covarianceClass_compact compactE out cp inn O T he sharp
  obtain ⟨L,hL⟩ := Ellipsoid.linear_optimal W O T wp defn rp he
  have opt : VectorRisk.bounds E O T ε L (VectorRisk.risk E O T ε) := eq ▸ hL
  have prior := VectorRisk.risk_mono (isCompact_closedBall (0 : Space n) M)
    (show K⊆Metric.closedBall 0 M from fun x hx => by simpa using hx.1) O T (show ε≤ε from le_rfl)
  have bound := VectorRisk.risk_mono compactE (Subset.rfl (s:=E)) O T (show ε≤C*ε by nlinarith)
  have full : VectorRisk.risk E O T (C*ε) ≤ C*VectorRisk.risk K O T ε := by
    have h := mul_le_mul_of_nonneg_left low (zero_le_one.trans cp)
    rwa [←mul_assoc,mul_inv_cancel₀ (zero_lt_one.trans_le cp).ne',one_mul] at h
  exact ⟨inn,half,out,low,le_min high prior,(min_le_left ..).trans (bound.trans full),all,L,opt,all L opt⟩

/-- Specializing the minimizing weight gives all the original geometry and risk
conclusions with the minimum of the spread and dimension coefficients. -/
theorem refined_recovery_comparison (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (he : 0≤ε)
    (O : Space n →L[ℝ] F) (T : Space n →L[ℝ] G) :
    let B := refinedBeta a k δ
    let K := covarianceClass A k δ M
    let E := recoveryEllipsoid (spectralDeficit v a k) B δ M
    let C := 2+2*B/sqrt 3
    (∀ x ∈ E, C⁻¹ • x ∈ halfDiff K) ∧ halfDiff K⊆E ∧ K⊆E ∧
      C⁻¹*VectorRisk.risk E O T (C*ε) ≤ VectorRisk.risk K O T ε ∧
      VectorRisk.risk K O T ε ≤ min (VectorRisk.risk E O T ε) (VectorRisk.risk (Metric.closedBall 0 M) O T ε) ∧
      min (VectorRisk.risk E O T ε) (VectorRisk.risk (Metric.closedBall 0 M) O T ε) ≤ C*VectorRisk.risk K O T ε ∧
      (∀ L : F → G, VectorRisk.bounds E O T ε L (VectorRisk.risk E O T ε) →
        VectorRisk.bounds K O T ε L (C*VectorRisk.risk K O T ε)) ∧
      ∃ L : F →L[ℝ] G, VectorRisk.bounds E O T ε L (VectorRisk.risk E O T ε) ∧
        VectorRisk.bounds K O T ε L (C*VectorRisk.risk K O T ε) := by
  let B := refinedBeta a k δ
  have bp : 0<B := refinedBeta_pos hf k δ
  simpa only [weightedEllipsoid_minimizing _ bp,(weightedFactor_minimum bp).1] using
    weighted_recovery_comparison hA hf k (le_rfl (a:=B)) (inv_pos.mpr (mul_pos (by positivity : 0<sqrt 3) bp))
      hd hm he O T
end
end Paper
