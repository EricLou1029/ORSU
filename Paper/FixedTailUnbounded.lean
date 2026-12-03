import Paper.FixedTailSymbol
import Paper.FixedTailLimits
import Paper.CubeStatements
import Paper.PairedCovariances
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Unbounded limiting ratios for *fixed* tail-supported experiments, §11. -/
noncomputable section
namespace Paper.FixedExperiment
open Set ScalarPrice PaperGeometry CubeRecovery SpectralRecovery Threshold ExactLifts PairedSpectra Real Filter
open scoped RealInnerProductSpace Topology

private theorem choose_symbol (B : ℝ) : ∃ n : ℕ, ∃ _hn : 0<n, ∃ R : ℝ, 1≤R ∧
    B≤‖schurMultiplier (symbol (n:=n) R)‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (2*π*B))
  have np : 0<n := by exact_mod_cast ((Real.exp_pos _).trans hn)
  obtain ⟨R,hR,large⟩ := exists_large_symbol np
  refine ⟨n,np,R,hR,le_trans ?_ large⟩
  rw [le_div_iff₀ (by positivity)]
  have logn := Real.log_lt_log (Real.exp_pos _) (show Real.exp (2*π*B)<(n:ℝ)+1 by linarith)
  rw [Real.log_exp] at logn
  have hn' : Real.log ((n:ℝ)+1)≤Sylvester.harmonicSum n := by
    simpa [harmonic,Sylvester.harmonicSum,one_div] using log_add_one_le_harmonic n
  linarith

theorem unbounded_fixed_tail_ratios (L : ℝ) :
    ∃ n s : ℕ, ∃ hn : 0<n, ∃ R : ℝ, ∃ hR : 1≤R,
      ∃ U : Space n →L[ℝ] Space (3^s-s), ∃ W : Space n →L[ℝ] Space s, ∃ p q : ℝ,
      let A := covariance true n R
      let K := fun δ => covarianceClass A (cutoff hn) δ 1
      let e := (frameSplit (ordered_frame (n:=n) true hR).1 (indices n)).toContinuousLinearEquiv.toContinuousLinearMap
      let O := (liftTail U).comp e
      let T := (liftTail W).comp e
      0<p ∧ L<q/p ∧
      Tendsto (fun δ => VectorRisk.risk (K δ) O T 0/δ) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun δ => VectorRisk.linearRisk (K δ) O T 0/δ) (𝓝[>] 0) (𝓝 q) ∧
      Tendsto (fun δ => VectorRisk.linearRisk (K δ) O T 0/VectorRisk.risk (K δ) O T 0) (𝓝[>] 0) (𝓝 (q/p)) := by
  let C : ℝ := (13/259)/(2*Real.sqrt π)
  have pos : 0<C := by dsimp [C]; positivity
  obtain ⟨s,hs⟩ := exists_nat_gt ((|L|/C+1)^2)
  have sp : 0<s := by exact_mod_cast ((sq_nonneg _).trans_lt hs)
  have high : L<C*√(s:ℝ) := by
    have sr := Real.lt_sqrt_of_sq_lt hs
    have base := (div_lt_iff₀ pos).mp (show |L|/C<√(s:ℝ) by linarith)
    nlinarith only [le_abs_self L,base]
  obtain ⟨n,hn,R,hR,large⟩ := choose_symbol (128*(2:ℝ)^(3^s)+6)
  let k := cutoff hn
  let z₀ : Fin n := ⟨0,hn⟩
  let j := indices n (.inr z₀)
  let f := spectrum true n R
  let A := covariance true n R
  let idx := indices n
  have hf := ordered_frame (n:=n) true hR
  have hA := covariance_positive (n:=n) true hR
  have kj : k<j := tail_index hn z₀
  have hj (i : Fin n) : j ≤ idx (.inr i) := by change n+0≤n+i.val; omega
  have gap : f j<f k := by
    dsimp only [f,k,j]; rw [spec_cutoff,spec_tail,gap_one]; linarith
  let c := covarianceGeometry hA hf k j idx (head_index hn) hj kj (M:=1) zero_lt_one gap
  have gp (i : Fin n) : 0<PairedSpectra.gap R i := zero_lt_one.trans_le (gap_bounds hR i).1
  have image : (c.M⁻¹ • coordDiag (PairedSpectra.gap R)) '' tailSet c=schurPrior (symbol R) := by
    apply tail_symbol_image c (base n R) _ _ gp (offset_nonneg hR)
    · change coordDiag (fun i : Fin n => f (idx (.inl i)))=_
      have eq (i : Fin n) : f (idx (.inl i))=base n R+offset R i := by simp [f,idx]
      simp only [eq]
    · change coordDiag (fun i : Fin n => f (idx (.inr i)))=_
      simp [f,idx]
  have z0 : offset R z₀=0 := by simp [offset,z₀]
  obtain ⟨Q,_,inside,outside⟩ := cauchy_cube_projection (PairedSpectra.gap R) (offset R) gp (offset_nonneg hR) z₀ z₀ z0 (3^s) large
  obtain ⟨inside,outside⟩ := cauchy_cube_unit Q inside outside
  let P := ((256/259:ℝ) • Q).comp (c.M⁻¹ • coordDiag (PairedSpectra.gap R))
  have pimage : P '' tailSet c=((256/259:ℝ) • Q) '' schurPrior (symbol R) := by
    rw [←image,Set.image_image]; rfl
  obtain ⟨U,W,rpos,ratio⟩ := cube_experiment_witness (tail_compact c) sp (c:=13/259) (by norm_num) (by norm_num) P
    (pimage ▸ inside) (pimage ▸ outside)
  let p := VectorRisk.risk (tailSet c) U W 0
  let q := VectorRisk.linearRisk (tailSet c) U W 0
  have lim := tail_covariance_limits hA hf k j idx (head_index hn) hj kj (M:=1) zero_lt_one gap U W
  refine ⟨n,s,hn,R,hR,U,W,p,q,rpos,high.trans_le ratio,lim.1,lim.2,?_⟩
  apply (lim.2.div lim.1 rpos.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with δ hp
  change (_/δ)/(_/δ)=_
  rw [div_div_div_cancel_right₀ (ne_of_gt (hp : 0<δ))]
end Paper.FixedExperiment
