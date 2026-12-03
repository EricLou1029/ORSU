import Paper.CubeStatements

/-! Appendix H, exact net sizes, decimal coefficients, and the pointwise covariance price. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice ExactLifts Threshold SpectralRecovery Real
open scoped ENNReal
variable {n r s t p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem net_coefficients (p : ℕ) :
    ⌈(1+2/(1/2:ℝ))^p⌉₊=5^p ∧ ⌈(1+2/(1:ℝ))^p⌉₊=3^p ∧
    cubeConstant*(1-(1/2:ℝ)^2/2)=91/(2072*√5) ∧ 0.01964<91/(2072*√5) ∧
    cubeConstant*(1-(1:ℝ)^2/2)=13/(518*√5) ∧ 0.01122<13/(518*√5) := by
  have root : √5<(22361:ℝ)/10000 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [show (1+2/(1/2:ℝ))=5 by norm_num]; exact_mod_cast Nat.ceil_natCast (5^p)
  · rw [show (1+2/(1:ℝ))=3 by norm_num]; exact_mod_cast Nat.ceil_natCast (3^p)
  · unfold cubeConstant; ring
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · unfold cubeConstant; ring
  · rw [lt_div_iff₀ (by positivity)]; linarith

theorem small_dimension_min {m p : ℕ} {q : ℝ} (hq : 1≤q) (small : q<1030 ∨ m≤1) :
    min (p:ℝ) (min (1+log ((m:ℝ)+1)) (growth q))<4 := by
  apply lt_of_le_of_lt (min_le_right ..)
  rcases small with h|h
  · apply lt_of_le_of_lt (min_le_right ..)
    have hu : exp 1+q<(2:ℝ)^11 := by norm_num; linarith [exp_one_lt_three]
    have cmp := log_lt_log (by positivity : 0<exp 1+q) hu
    rw [log_pow] at cmp
    have l : log (exp 1+q)<8 := by norm_num at cmp; linarith [log_two_lt_d9]
    have lp : 0<log (exp 1+q) := log_pos (by linarith [exp_pos (1:ℝ)])
    have bound := log_lt_log lp l
    rw [show (8:ℝ)=2^3 by norm_num,log_pow] at bound
    unfold growth; norm_num at bound; linarith [log_two_lt_d9]
  · apply lt_of_le_of_lt (min_le_left ..)
    have hm : (m:ℝ)≤1 := by exact_mod_cast h
    linarith [log_le_log (by positivity : 0<(m:ℝ)+1) (show (m:ℝ)+1≤2 by linarith),log_two_lt_d9]

theorem net_parameter_price {K : Set (Space n)} (ck : IsCompact K) (hp : 0<p)
    {ρ : ℝ} (hr : 0<ρ) (hr1 : ρ≤1) (Q : Space n →L[ℝ] Space ⌈(1+2/ρ)^p⌉₊)
    (inside : cube _ cubeConstant⊆Q '' K) (outside : Q '' K⊆cube _ 1) :
    ENNReal.ofReal (cubeConstant*(1-ρ^2/2)*sphericalConstant p/√(2*(p:ℝ)/(p+1:ℝ))) ≤
      noiselessPrice (⌈(1+2/ρ)^p⌉₊-p) p K := by
  obtain ⟨O,T,_,_,_,_,h⟩ := recovery_from_cube_image ck hp hr hr1 (by linarith [cubeConstant_gt])
    cubeConstant_le_one Q inside outside
  obtain ⟨pos,lower⟩ := h 0 le_rfl
  simp only [zero_mul,add_zero,mul_one] at lower
  change ENNReal.ofReal _ ≤ ⨆ (A : Space n →L[ℝ] Space (⌈(1+2/ρ)^p⌉₊-p)) (B : Space n →L[ℝ] Space p),
    quotient (VectorRisk.linearRisk K A B 0) (VectorRisk.risk K A B 0)
  apply le_iSup_of_le O; apply le_iSup_of_le T
  simpa [quotient,pos.ne'] using ENNReal.ofReal_le_ofReal lower

theorem covariance_net_price (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    (δ M : ℝ) (ι : Fin t ↪ Fin s) (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ)
    (hp : 0<p) {ρ : ℝ} (hr : 0<ρ) (hr1 : ρ≤1) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let q := modelParameter δ M (Threshold.cauchy g α)
    let d := ⌈(1+2/ρ)^p⌉₊
    128*(2:ℝ)^d+6≤q → ENNReal.ofReal (cubeConstant*(1-ρ^2/2)*sphericalConstant p/√(2*(p:ℝ)/(p+1:ℝ))) ≤
      noiselessPrice (d-p) p (covarianceClass A k δ M) := by
  intro g α q d large
  obtain ⟨Q,inside,outside⟩ := (covariance_cube hA hf k idx hh ht δ M ι deep d).2 large
  exact net_parameter_price covarianceClass_compact hp hr hr1 Q inside outside

theorem covariance_pointwise_price (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (hp : 0<p) :
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let q := modelParameter δ M (Threshold.cauchy g α)
    ENNReal.ofReal (cubeConstant/(2*√(8*π))*√(min (p:ℝ) (growth q))) ≤
      targetNoiselessPrice p (covarianceClass A k δ M) := by
  intro g α q
  obtain ⟨i₀,zero⟩ : ∃ i, α i=0 := by
    obtain ⟨z,eq⟩ := idx.surjective k; rcases z with i|j
    · exact ⟨i,by simp [α,eq]⟩
    · exact False.elim ((ht j).ne eq.symm)
  have gp (j) : 0<g j := by dsimp [g]; linarith [(deep (ι j)).mp (mem_range_self j)]
  have q1 : 1≤q := by
    change 1≤modelParameter δ M (Threshold.cauchy g α)
    unfold modelParameter; split_ifs with valid
    · exact one_le_multiplier _ i₀ (fun j => by simp [Threshold.cauchy,zero,(gp j).ne']) ⟨0,valid.2.2⟩
    · exact le_rfl
  apply unrestricted_cube_price covarianceClass_compact ⟨0,zero_mem_covarianceClass hA hd hm⟩
    (fun _ hx => covarianceClass_neg hx) (by linarith [cubeConstant_gt]) cubeConstant_le_one hp q1
  exact fun d => (covariance_cube hA hf k idx hh ht δ M ι deep d).2

end Paper.CubeRecovery
