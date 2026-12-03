import Mathlib.Analysis.Matrix.Normed
import Paper.ThresholdNorm
import Paper.LorentzEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two positive Cauchy symbols of the paired-spectra example. -/
noncomputable section
namespace Paper.PairedSpectra
open ExactLifts JointOuter Threshold ScalarPrice Real Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
variable {n : ℕ}

def gap (R : ℝ) (j : Fin n) := R^j.val

def offset (R : ℝ) (i : Fin n) : ℝ :=
  if i.val=0 then 0 else R^((i:ℝ)-1/2)

def symbol (R : ℝ) : Mat n n := Threshold.cauchy (gap R) (offset R)

theorem symbol_entry {R : ℝ} (hR : 0<R) (i j : Fin n) :
    symbol R j i=if i.val=0 then 1 else (1+R^((i:ℝ)-(j:ℝ)-1/2))⁻¹ := by
  have pos : 0<R^j.val := pow_pos hR _
  by_cases h : i.val=0
  · simp [symbol,Threshold.cauchy,gap,offset,h,pos.ne']
  · simp only [symbol,Threshold.cauchy,gap,offset,if_neg h]
    have sub : (i:ℝ)-(j:ℝ)-1/2=((i:ℝ)-1/2)-(j:ℝ) := by ring
    have ratio : R^((i:ℝ)-(j:ℝ)-1/2)=R^((i:ℝ)-1/2)/R^j.val := by rw [sub,Real.rpow_sub hR,Real.rpow_natCast]
    rw [ratio,one_add_div pos.ne']
    exact (inv_div ..).symm

theorem entry_limit (i j : Fin n) : Tendsto (fun R : ℝ => symbol R j i)
    atTop (𝓝 (TriangularLower.mask n j i)) := by
  by_cases h : i.val=0
  · have eq : (fun R : ℝ => symbol R j i) =ᶠ[atTop] fun _ => (1:ℝ) := by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R pos
      simp [symbol_entry pos,h]
    have ij : i≤j := by change i.val≤j.val; omega
    simpa [TriangularLower.mask,ij] using tendsto_const_nhds.congr' eq.symm
  have eq : (fun R : ℝ => symbol R j i) =ᶠ[atTop]
      fun R => (1+R^((i:ℝ)-(j:ℝ)-1/2))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R pos
    simp [symbol_entry pos,h]
  apply Tendsto.congr' eq.symm
  by_cases ij : i≤j
  · have e : (i:ℝ)-(j:ℝ)-1/2<0 := by exact sub_neg.mpr (lt_of_le_of_lt (sub_nonpos.mpr (by exact_mod_cast (show i.val≤j.val from ij))) (by norm_num))
    have t := tendsto_rpow_neg_atTop (neg_pos.mpr e)
    simp only [neg_neg] at t
    simpa [TriangularLower.mask,ij] using (tendsto_const_nhds.add t).inv₀ (by norm_num : (1:ℝ)+0≠0)
  · have hij : (j:ℕ) + 1 ≤ (i:ℕ) := by change ¬ i.val ≤ j.val at ij; omega
    have ijr : (j:ℝ)+1≤(i:ℝ) := by exact_mod_cast hij
    have t := tendsto_rpow_atTop (show 0<(i:ℝ)-(j:ℝ)-1/2 by linarith)
    have t' : Tendsto (fun R : ℝ => 1+R^((i:ℝ)-(j:ℝ)-1/2)) atTop atTop :=
      tendsto_const_nhds.add_atTop t
    rw [TriangularLower.mask,if_neg ij]
    exact tendsto_inv_atTop_zero.comp t'

def symbolMap (s r : ℕ) : Mat s r →ₗ[ℝ] (Op s r →L[ℝ] Op s r) where
  toFun := schurMultiplier
  map_add' D B := by
    ext Y x j
    change (action (Matrix.hadamard (D+B) (entries Y)) x) j= (action (Matrix.hadamard D (entries Y)) x) j+(action (Matrix.hadamard B (entries Y)) x) j
    simp only [action_coord,mulVec,dotProduct,hadamard_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a D := by
    ext Y x j
    change (action (Matrix.hadamard (a • D) (entries Y)) x) j= a*(action (Matrix.hadamard D (entries Y)) x) j
    simp only [action_coord,mulVec,dotProduct,hadamard_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem multiplier_limit (n : ℕ) :
    Tendsto (fun R : ℝ => ‖schurMultiplier (symbol (n:=n) R)‖) atTop
      (𝓝 ‖schurMultiplier (TriangularLower.mask n)‖) := by
  have t : Tendsto (symbol (n:=n)) atTop (𝓝 (TriangularLower.mask n)) :=
    tendsto_pi_nhds.mpr (fun j => tendsto_pi_nhds.mpr (fun i => entry_limit i j))
  let F : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Op n n →L[ℝ] Op n n) := (symbolMap n n).comp (Matrix.ofLinearEquiv ℝ).toLinearMap
  have ct : Continuous F := by exact LinearMap.continuous_of_finiteDimensional (𝕜:=ℝ) (E:=Fin n → Fin n → ℝ) (F':=Op n n →L[ℝ] Op n n) F
  have pt : Tendsto (fun R : ℝ => fun j i : Fin n => symbol R j i) atTop (𝓝 (fun j i : Fin n => TriangularLower.mask n j i)) := t
  have nc : Continuous (fun q : (Op n n →L[ℝ] Op n n) => ‖q‖) := @continuous_norm (Op n n →L[ℝ] Op n n) _
  exact (nc.comp ct).continuousAt.tendsto.comp pt

theorem exists_large_symbol (hn : 0<n) :
    ∃ R : ℝ, 1≤R ∧ Sylvester.harmonicSum n/(2*π)≤‖schurMultiplier (symbol (n:=n) R)‖ := by
  have pos := Lorentz.harmonic_pos hn
  have low := triangular_lower hn
  have strict : Sylvester.harmonicSum n/(2*π)< ‖schurMultiplier (TriangularLower.mask n)‖ := by
    apply lt_of_lt_of_le _ low
    exact div_lt_div_of_pos_left pos pi_pos (by linarith [pi_pos])
  obtain ⟨R,hr,hl⟩ := ((eventually_ge_atTop (1:ℝ)).and ((multiplier_limit n).eventually (lt_mem_nhds strict))).exists
  exact ⟨R,hr,hl.le⟩

theorem flat_symbol_norm (hn : 0<n) {R : ℝ} (hR : 0<R) :
    ‖schurMultiplier (Threshold.cauchy (gap (n:=n) R) (0:Vec n))‖=1 := by
  have allone : Threshold.cauchy (gap (n:=n) R) (0:Vec n)=(Matrix.of fun _ _ => (1:ℝ)) := by
    ext j i; simp [gap,Threshold.cauchy,(pow_pos hR j.val).ne']
  have eq : schurMultiplier (Matrix.of fun (_ _ : Fin n) => (1:ℝ))=ContinuousLinearMap.id ℝ (Op n n) := by
    ext Y : 1
    change action (Matrix.hadamard (Matrix.of fun (_ _ : Fin n) => (1:ℝ)) (entries Y))=Y
    have eqM : Matrix.hadamard (Matrix.of fun (_ _ : Fin n) => (1:ℝ)) (entries Y)=entries Y := by
      apply Matrix.ext; intro j i; rw [Matrix.hadamard_apply,Matrix.of_apply,one_mul]
    rw [eqM,action_entries]
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [allone,eq,ContinuousLinearMap.norm_id]

end Paper.PairedSpectra
