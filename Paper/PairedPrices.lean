import Paper.PairedCovariances
import Paper.PriceTheorems
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The bounded and divergent prices of the two paired covariance sequences. -/
noncomputable section
namespace Paper.PairedSpectra
open ScalarPrice ExactLifts Threshold Set SpectralRecovery GaussianClip CubeRecovery Real Filter
open scoped Topology ENNReal

def chosenRadius (n : ℕ) (hn : 0<n) := Classical.choose (exists_large_symbol hn)
theorem chosen_bounds (n : ℕ) (hn : 0<n) : 1≤chosenRadius n hn ∧
    Sylvester.harmonicSum n/(2*π)≤‖schurMultiplier (symbol (n:=n) (chosenRadius n hn))‖ :=
  Classical.choose_spec (exists_large_symbol hn)

theorem flat_price_bound {n : ℕ} (hn : 0<n) {R : ℝ} (hR : 1≤R) (m p : ℕ) :
    allNoisePrice m p (covarianceClass (covariance false n R) (cutoff hn) (1/4) 1) ≤ ENNReal.ofReal (2*√15) := by
  apply iSup_le; intro O; apply iSup_le; intro T; apply iSup_le; intro ε
  let K := covarianceClass (covariance false n R) (cutoff hn) (1/4) 1
  have L : 0≤VectorRisk.linearRisk K O T ε := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
  have Q : 0≤VectorRisk.risk K O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  apply (quotient_le_iff L Q (by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤15),sqrt_nonneg 15] : 1≤2*√15)).mpr
  obtain ⟨Z,_,bound,le⟩ := corollary_10_2 (covariance_positive false hR) (ordered_frame false hR)
    (cutoff hn) (indices n) (head_index hn) (tail_index hn) (δ:=1/4) (M:=1) (by norm_num) (by norm_num)
    ε.property (Function.Embedding.refl _) (deep_all false hn hR) (⟨0,hn⟩ : Fin n) O T
  have inf := csInf_le (show BddBelow {d | ∃ Z : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε Z d} from
    ⟨0,fun _ ⟨_,h⟩ => h.1⟩) (show _ from ⟨Z,bound⟩)
  apply (inf.trans le).trans
  apply mul_le_mul_of_nonneg_right _ Q
  simp only [Function.Embedding.refl_apply,model_symbol]
  change 2*√5*√((if (ε:ℝ)=0 then 1 else 2)+(psi ‖schurMultiplier (Threshold.cauchy (gap (n:=n) R) (0:Vec n))‖)^2)≤2*√15
  rw [flat_symbol_norm hn (zero_lt_one.trans_le hR)]
  have ps : psi 1=1 := min_eq_left (by linarith [sqrt_nonneg (log (4^4*K₀*spectralFactor 1))])
  rw [ps,one_pow]
  have e : (if (ε:ℝ)=0 then (1:ℝ) else 2)≤2 := by split_ifs <;> norm_num
  calc _ ≤ 2*√5*√3 := by gcongr; linarith
       _ = _ := by rw [mul_assoc,←sqrt_mul (by norm_num : (0:ℝ)≤5)]; norm_num

theorem varied_lower {n : ℕ} (hn : 0<n) {R : ℝ} (hR : 1≤R) :
    ENNReal.ofReal (lowerConstant*√(min (min (n:ℝ) (1+log ((n:ℝ)+1))) (growth ‖schurMultiplier (symbol (n:=n) R)‖))) ≤
    noiselessPrice n n (covarianceClass (covariance true n R) (cutoff hn) (1/4) 1) := by
  have H := covariance_noiseless_lower (m:=n) (covariance_positive true hR) (ordered_frame true hR)
    (cutoff hn) (indices n) (head_index hn) (tail_index hn) (δ:=1/4) (M:=1) (by norm_num) (by norm_num) hn
    (Function.Embedding.refl _) (deep_all true hn hR)
  simpa only [Function.Embedding.refl_apply,model_symbol,if_true,modelParameter,
    if_pos (show 0<(1/4:ℝ) ∧ 0<(1:ℝ) ∧ 0<n by exact ⟨by norm_num,by norm_num,hn⟩),symbol] using H

/-- Parameterizing dimension by n+2 avoids empty models and covers exactly all n≥2. -/
theorem paired_price_divergence :
    Tendsto (fun d : ℕ => let n:=d+2; let h : 0<n := by dsimp [n]; omega
      noiselessPrice n n (covarianceClass (covariance true n (chosenRadius n h)) (cutoff h) (1/4) 1))
      atTop (𝓝 ⊤) := by
  let N := fun d : ℕ => d+2
  have hn (d) : 0<N d := by dsimp [N]; omega
  let q := fun d => ‖schurMultiplier (symbol (n:=N d) (chosenRadius (N d) (hn d)))‖
  have nc : Tendsto (fun d => (N d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by dsimp [N]; omega : ∀ n, n≤N n) tendsto_id)
  have ns : Tendsto (fun d => (N d:ℝ)+1) atTop atTop := nc.atTop_add tendsto_const_nhds
  have H (m : ℕ) : log ((m:ℝ)+1)≤Sylvester.harmonicSum m := by
    simpa [harmonic,Sylvester.harmonicSum,one_div] using log_add_one_le_harmonic m
  have hr : Tendsto (fun d => Sylvester.harmonicSum (N d)) atTop atTop :=
    tendsto_atTop_mono (fun d => H (N d)) (tendsto_log_atTop.comp ns)
  have qr : Tendsto q atTop atTop := tendsto_atTop_mono (fun d => (chosen_bounds (N d) (hn d)).2)
    (by simpa only [div_eq_mul_inv] using hr.atTop_mul_const (inv_pos.mpr (mul_pos zero_lt_two pi_pos)))
  have g : Tendsto (fun d => growth (q d)) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop qr)))
  have l : Tendsto (fun d => 1+log ((N d:ℝ)+1)) atTop atTop := tendsto_const_nhds.add_atTop (tendsto_log_atTop.comp ns)
  have m : Tendsto (fun d => min (min (N d:ℝ) (1+log ((N d:ℝ)+1))) (growth (q d))) atTop atTop := by
    apply tendsto_atTop.mpr; intro b
    filter_upwards [nc.eventually_ge_atTop b,l.eventually_ge_atTop b,g.eventually_ge_atTop b] with d x y z
    exact le_min (le_min x y) z
  exact tendsto_nhds_top_mono' (ENNReal.tendsto_ofReal_atTop.comp ((tendsto_sqrt_atTop.comp m).const_mul_atTop lowerConstant_pos))
    (fun d => varied_lower (hn d) (chosen_bounds (N d) (hn d)).1)

end Paper.PairedSpectra
