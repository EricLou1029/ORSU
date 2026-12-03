import Paper.NoiseWindowEstimates

/-! The full-window threshold and zero-datum prior comparison after Proposition 5.3. -/
noncomputable section
namespace Paper.NoiseWindow
open ScalarPrice Set
variable {n m p t : ℕ}

theorem full_window_of_maximum (g : Fin t → ℝ) {δ η G : ℝ}
    (maximum : IsGreatest (range g) G) (deep : ∀ j, 2*δ<g j) (hd : 0<δ) (he : 0<η)
    (small : η≤δ/(G-δ)) : {j | g j≤δ*(1+η⁻¹)}=univ := by
  obtain ⟨j,eq⟩ := maximum.1
  have gp : 0<G-δ := by linarith [deep j]
  have bound := (le_div_iff₀ gp).mp small
  apply eq_univ_of_forall; intro i
  have h := maximum.2 (mem_range_self i)
  change g i≤δ*(1+η⁻¹)
  rw [mul_add,mul_one,←div_eq_mul_inv,←sub_le_iff_le_add']
  apply (le_div_iff₀ he).mpr
  nlinarith [mul_le_mul_of_nonneg_right h he.le]

theorem prior_le_noisy {A : Endom n} (k : Fin n) {δ M η : ℝ} (hA : A.IsPositive)
    (hd : 0≤δ) (hm : 0≤M) (he : 0≤η) (he1 : η≤1) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space p) (contract : ‖O‖≤1) :
    let K := covarianceClass A k δ M
    η*VectorRisk.risk K (0 : Space n →L[ℝ] Space m) T 0 ≤ VectorRisk.risk K O T (η*M) := by
  intro K
  obtain ⟨x,hx,h⟩ := (vector_prior (m:=m) covarianceClass_compact
    ⟨0,zero_mem_covarianceClass hA hd hm⟩ (fun _ mem => covarianceClass_neg mem) T).1
  have sub : η • x∈K := covarianceClass_star.smul_mem hx he he1
  have diff : η • x∈halfDiff K := by
    refine ⟨_,sub,_,covarianceClass_neg sub,?_⟩
    rw [sub_neg_eq_add,←two_smul ℝ,smul_smul]; norm_num
  have obs : ‖O (η • x)‖≤η*M := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left ((O.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg _) contract).trans hx.1)) he
  have lower := VectorRisk.ambiguity_le_vector_risk covarianceClass_compact O T diff obs
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg he] at lower
  change ‖T x‖=VectorRisk.risk K (0 : Space n →L[ℝ] Space m) T 0 at h
  rwa [←h]
end Paper.NoiseWindow
