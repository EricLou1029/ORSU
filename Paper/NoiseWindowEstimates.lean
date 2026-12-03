import Paper.NoiseWindowPrices
import Paper.WeightedSylvester
import Mathlib.Data.Fin.Tuple.Sort

/-! Explicit positive-noise estimates following Proposition 5.3. -/
noncomputable section
namespace Paper.NoiseWindow
open Set ScalarPrice SpectralRecovery ExactLifts Threshold JointOuter Real
open scoped Pointwise RealInnerProductSpace ENNReal
variable {n m p r s t w : ℕ}

theorem normalizedPrice_le_inverse {A : Endom n} (k : Fin n) {δ M η : ℝ} (he : 0<η) (he₁ : η≤1) :
    normalizedPrice m p (covarianceClass A k δ M) (η*M)≤ENNReal.ofReal η⁻¹ := by
  let K := covarianceClass A k δ M
  apply iSup_le; intro O; apply iSup_le; intro T
  let R := VectorRisk.risk K O.val T.val (η*M)
  have hn : 0≤R := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  have b : VectorRisk.bounds K O.val T.val (η*M) (0 : Space m →L[ℝ] Space p) (η⁻¹*R) := by
    refine ⟨mul_nonneg (inv_nonneg.mpr he.le) hn,fun x hx _ _ => ?_⟩
    let y := η • x
    have hy : y∈K := covarianceClass_star.smul_mem hx he.le he₁
    have diff : y∈halfDiff K := by
      refine ⟨y,hy,-y,covarianceClass_neg hy,?_⟩
      rw [sub_neg_eq_add,←two_smul ℝ,smul_smul]; norm_num
    have obs : ‖O.val y‖≤η*M := by
      rw [show y=η • x from rfl,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos he]
      apply mul_le_mul_of_nonneg_left _ he.le
      exact (O.val.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg _) O.property).trans hx.1)
    have lower := VectorRisk.ambiguity_le_vector_risk covarianceClass_compact O.val T.val diff obs
    rw [show y=η • x from rfl,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos he] at lower
    change η*‖T.val x‖≤R at lower
    simpa [←div_eq_inv_mul,le_div_iff₀ he,mul_comm] using lower
  have hz : 0≤VectorRisk.linearRisk K O.val T.val (η*M) := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
  apply (quotient_le_iff hz hn ((one_le_inv₀ he).mpr he₁)).mpr
  exact csInf_le (s:={r | ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds K O.val T.val (η*M) L r})
    ⟨0,fun _ ⟨_,h⟩ => h.1⟩ ⟨0,b⟩

theorem cauchy_spread (g : Vec (s+1)) (a : Vec r) {lo hi : ℝ} (lp : 0<lo)
    (l : ∀ j,lo≤g j) (h : ∀ j,g j≤hi) (ha : ∀ i,0≤a i) :
    ‖schurMultiplier (Threshold.cauchy g a)‖ ≤ 1+log (hi/lo)/4 := by
  let σ := Tuple.sort (fun j => -g j)
  let b := (EuclideanSpace.basisFun (Fin (s+1)) ℝ).reindex σ.symm
  let c := EuclideanSpace.basisFun (Fin r) ℝ
  have gp j := lp.trans_le (l j)
  have anti : Antitone (g ∘ σ) := by
    intro i j h
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -g k) h)
  have hl := (l 0).trans (h 0)
  have lim := log_nonneg ((one_le_div lp).mpr hl)
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro F
  let B := Threshold.cauchy g a
  have entry (i j) : ⟪b i,schurMultiplier B F (c j)⟫ = Sylvester.weight (g (σ i)) (a j)*⟪b i,F (c j)⟫ := by
    rw [show b i=EuclideanSpace.single (σ i) (1:ℝ) from by simp [b,OrthonormalBasis.reindex_apply]]
    rw [←action_entries F,schur_action]
    simp [c,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,action_coord,Matrix.mulVec,
      dotProduct,PiLp.single_apply,B,Threshold.cauchy,Sylvester.weight]
    left
    calc _ = (action (entries F) (EuclideanSpace.single j 1)) (σ i) := by simp [action_coord,Matrix.mulVec,dotProduct,PiLp.single_apply,-action_entries]
         _ = _ := by rw [action_entries]
  have step := Sylvester.weight_spread b c (g ∘ σ) a (fun j => gp (σ j)) anti ha (schurMultiplier B F) F entry
  apply step.trans; apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
  have ratio : (g ∘ σ) 0/(g ∘ σ) (Fin.last s) ≤ hi/lo := by
    exact div_le_div₀ (lp.le.trans hl) (h _) lp (l _)
  have lg := log_le_log (div_pos (gp _) (gp _)) ratio
  exact add_le_add_right (div_le_div_of_nonneg_right lg (by norm_num : (0:ℝ)≤4)) _
/-- Explicit logarithmic spectral-spread estimate for the true positive-noise window. -/
theorem parameter_spread (g : Vec t) (a : Vec r) (ha : ∀ i,0≤a i) (ρ : Fin w ↪ Fin t)
    {δ M η : ℝ} (hη : 0<η) (small : η<1) (deep : ∀ j,2*δ≤g (ρ j))
    (window : ∀ j,g (ρ j)≤δ*(1+η⁻¹)) :
    parameter η δ M (Threshold.cauchy g a) ρ ≤ 1+log ((1+η⁻¹)/2)/4 := by
  rw [parameter,if_neg hη.ne',if_neg (not_le.mpr small)]
  have h : 1≤η⁻¹ := (one_le_inv₀ hη).mpr small.le
  have hl : 0≤log ((1+η⁻¹)/2) := log_nonneg (by linarith)
  by_cases pos : 0<δ ∧ 0<M ∧ 0<w
  · rw [modelParameter,if_pos pos]
    rcases w with _|w
    · exact False.elim (Nat.lt_irrefl _ pos.2.2)
    · have le := cauchy_spread (g ∘ ρ) a (by linarith [pos.1] : 0<2*δ) deep window ha
      change ‖schurMultiplier (Threshold.cauchy (g ∘ ρ) a)‖ ≤ _
      rwa [show δ*(1+η⁻¹)/(2*δ)=(1+η⁻¹)/2 by field_simp [pos.1.ne']] at le
  · rw [modelParameter,if_neg pos]; linarith
end Paper.NoiseWindow
