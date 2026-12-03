import Paper.FixedTailExperiment
import Paper.CubePriceLower

/-! The cube image gives an actual experiment with positive nonlinear error
and a large ratio; the fixed spectral chart preserves its two coefficients. -/
noncomputable section
namespace Paper.FixedExperiment
open Set ScalarPrice PaperGeometry CubeRecovery Real Filter VectorRisk
open scoped RealInnerProductSpace Topology

theorem cube_experiment_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (compact : IsCompact K) {s : ℕ} (hs : 0<s)
    {c : ℝ} (hc : 0<c) (hc₁ : c≤1) (Q : E →L[ℝ] Space (3^s))
    (inside : cube _ c ⊆ Q '' K) (outside : Q '' K ⊆ cube _ 1) :
    ∃ O : E →L[ℝ] Space (3^s-s), ∃ T : E →L[ℝ] Space s,
      0<VectorRisk.risk K O T 0 ∧ c/(2*√π)*√s ≤ VectorRisk.linearRisk K O T 0 / VectorRisk.risk K O T 0 := by
  have dimEq : ⌈(1+2/(1:ℝ))^s⌉₊=3^s := by
    norm_num only [div_one,show (1:ℝ)+2=3 by norm_num]; exact_mod_cast Nat.ceil_natCast (3^s)
  have expmt := @recovery_from_cube_image E _ _ _ K compact s hs 1 c zero_lt_one le_rfl hc hc₁
  rw [dimEq] at expmt
  obtain ⟨O,T,_,_,_,_,error⟩ := expmt Q inside outside
  obtain ⟨pos,lower⟩ := error 0 le_rfl
  refine ⟨O,T,pos,?_⟩
  let j := √(2*(s:ℝ)/(s+1:ℝ))
  have g := sphericalConstant_div_jung_lower hs
  have step : √s/√π ≤ sphericalConstant s/j := by
    rw [←Real.sqrt_div (Nat.cast_nonneg _)]
    exact (Real.sqrt_le_sqrt ((div_le_div_iff_of_pos_right pi_pos).mpr (by linarith))).trans g
  calc _ = c/2*(√s/√π) := by ring
       _ ≤ c/2*(sphericalConstant s/j) := mul_le_mul_of_nonneg_left step (by positivity)
       _ ≤ _ := by
         norm_num [j,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] at lower ⊢
         exact lower

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}
  {N G : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G]

theorem tail_covariance_limits (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k j : Fin n) (idx : ι ⊕ κ ≃ Fin n) (hi : ∀ i,idx (.inl i)≤k) (hj : ∀ i,j ≤ idx (.inr i))
    (hkj : k<j) {M : ℝ} (hM : 0<M) (hg : a j<a k)
    (U : EuclideanSpace ℝ κ →L[ℝ] N) (W : EuclideanSpace ℝ κ →L[ℝ] G) :
    let c := covarianceGeometry hA hf k j idx hi hj hkj hM hg
    let e := (frameSplit hf.1 idx).toContinuousLinearEquiv.toContinuousLinearMap
    let O := (liftTail U).comp e
    let T := (liftTail W).comp e
    Tendsto (fun δ => VectorRisk.risk (covarianceClass A k δ M) O T 0/δ) (𝓝[>] 0)
      (𝓝 (VectorRisk.risk (tailSet c) U W 0)) ∧
    Tendsto (fun δ => VectorRisk.linearRisk (covarianceClass A k δ M) O T 0/δ) (𝓝[>] 0)
      (𝓝 (VectorRisk.linearRisk (tailSet c) U W 0)) := by
  dsimp only
  let c := covarianceGeometry hA hf k j idx hi hj hkj hM hg
  let e := frameSplit hf.1 idx
  let O := (liftTail (E:=EuclideanSpace ℝ ι) U).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let T := (liftTail (E:=EuclideanSpace ℝ ι) W).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have reO : O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap=liftTail U := by
    apply ContinuousLinearMap.ext; intro x
    change liftTail U (e (e.symm x))=_; rw [e.apply_symm_apply]
  have reT : T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap=liftTail W := by
    apply ContinuousLinearMap.ext; intro x
    change liftTail W (e (e.symm x))=_; rw [e.apply_symm_apply]
  have det : (headMap (O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap.ker≤
      (headMap (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)).toLinearMap.ker := by rw [reO,reT,head_lift,head_lift]; simp
  obtain ⟨u,l,_,_⟩ := fixed_experiment_limits hA hf k j idx hi hj hkj hM hg (le_rfl : (0:ℝ)≤0) O T det
  dsimp only [e] at reO reT
  rw [reO,reT,tail_unrestricted] at u
  rw [reO,reT,tail_linear] at l
  simpa only [zero_mul] using And.intro u l
end Paper.FixedExperiment
