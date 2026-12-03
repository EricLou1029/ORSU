import Paper.ExactLiftsFactors
import Paper.HarmonicFactor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Chebyshev

/-! The logarithmic lower bound for the triangular mask in Lemma 9.1.
The test contraction is the cross Gram matrix of two orthonormal systems of
plane waves on [0,π]. Only its lower triangular entries are needed. -/
noncomputable section
namespace Paper.TriangularLower
open MeasureTheory Set Real Finset ExactLifts
open Matrix
open scoped RealInnerProductSpace ENNReal

private abbrev Plane := WithLp 2 (ℝ × ℝ)
private def μ : Measure ℝ := (ENNReal.ofReal π)⁻¹ • volume.restrict (Ioc 0 π)
private instance : IsFiniteMeasure μ := ⟨by
  simp [μ, Measure.smul_apply, Real.volume_Ioc, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top]⟩

private def wave (k φ t : ℝ) : Plane := WithLp.toLp 2 (cos (k*t+φ),sin (k*t+φ))

private theorem wave_mem (k φ : ℝ) : MemLp (wave k φ) 2 μ := by
  have cont : Continuous (wave k φ) := by unfold wave; fun_prop
  apply MemLp.of_bound cont.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall; intro t
  apply le_of_sq_le_sq _ zero_le_one
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖cos (k*t+φ)‖^2+‖sin (k*t+φ)‖^2≤_
  simp [Real.norm_eq_abs,cos_sq_add_sin_sq]

private def signal (k φ : ℝ) := (wave_mem k φ).toLp (wave k φ)

private theorem signal_inner (k l φ ψ : ℝ) :
    ⟪signal k φ,signal l ψ⟫ = π⁻¹ * ∫ t in (0:ℝ)..π, cos ((k-l)*t+(φ-ψ)) := by
  rw [MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le pi_pos.le]
  have ae : (fun t => ⟪signal k φ t,signal l ψ t⟫) =ᵐ[μ] (fun t => cos ((k-l)*t+(φ-ψ))) := by
    filter_upwards [(wave_mem k φ).coeFn_toLp,(wave_mem l ψ).coeFn_toLp] with t h₁ h₂
    change ⟪((wave_mem k φ).toLp _) t,((wave_mem l ψ).toLp _) t⟫=_
    rw [h₁,h₂]
    change cos (l*t+ψ)*cos (k*t+φ)+sin (l*t+ψ)*sin (k*t+φ)=_
    rw [show (k-l)*t+(φ-ψ)=(k*t+φ)-(l*t+ψ) by ring,cos_sub]; ring
  rw [integral_congr_ae ae]
  simp [μ,integral_smul_measure,pi_pos.le]

private theorem frequency_orth {k : ℕ} (shift φ : ℝ) :
    Orthonormal ℝ (fun i : Fin k => signal (2*(i.val:ℝ)+shift) φ) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [signal_inner,sub_self]
  by_cases h : i=j
  · simp [h,pi_ne_zero]
  · rw [if_neg h]
    let a : ℤ := 2*((i.val:ℤ)-j.val)
    have ident : 2*(i.val:ℝ)+shift-(2*(j.val:ℝ)+shift)=(a:ℝ) := by dsimp [a]; push_cast; ring
    have nz : (a:ℝ) ≠ 0 := by rw [← ident]; intro he; apply h; apply Fin.ext; exact_mod_cast (by linarith : (i.val:ℝ)=j.val)
    simp only [ident,add_zero]
    rw [intervalIntegral.integral_comp_mul_left cos nz,integral_cos]
    simp [sin_int_mul_pi]

private def gram (k : ℕ) : Mat k k := fun j i =>
  ⟪signal (2*(j.val:ℝ)+1) 0,signal (2*(i.val:ℝ)+0) (π/2)⟫

theorem test_contraction (k : ℕ) : contraction (gram k) 1 := by
  classical
  intro x
  let f := fun i : Fin k => signal (2*(i.val:ℝ)+0) (π/2)
  let g := fun j : Fin k => signal (2*(j.val:ℝ)+1) 0
  let p := ∑ i, x i • f i
  have coord (i) : (gram k *ᵥ x) i = ⟪g i,p⟫ := by
    simp [p,Matrix.mulVec,dotProduct,inner_sum,real_inner_smul_right,gram,f,g,mul_comm]
  have orthF : Orthonormal ℝ f := frequency_orth _ _
  have orthG : Orthonormal ℝ g := frequency_orth _ _
  have sq : ‖p‖^2 = ∑ i, x i^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold p
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp orthF,mul_ite,mul_one,mul_zero,pow_two]
    simp
  have hh := orthG.sum_inner_products_le (s := univ) p
  simpa only [coord,Real.norm_eq_abs,sq_abs,sq,one_pow,one_mul] using hh

theorem gram_lower {k : ℕ} {i j : Fin k} (h : i≤j) :
    gram k j i = 2/(π*(2*((j.val:ℝ)-i.val)+1)) := by
  let a : ℝ := 2*((j.val:ℝ)-i.val)+1
  have hi : (i.val:ℝ) ≤ j.val := by exact_mod_cast h
  have ap : 0 < a := by dsimp [a]; linarith
  have fr : 2*(j.val:ℝ)+1-(2*(i.val:ℝ)+0)=a := by dsimp [a]; ring
  unfold gram
  rw [signal_inner,fr]
  simp_rw [show ∀ t : ℝ, a*t+(0-π/2)=a*t-π/2 by intro t; ring,cos_sub_pi_div_two]
  rw [intervalIntegral.integral_comp_mul_left sin ap.ne',integral_sin]
  have hr : a*π = ((j.val-i.val:ℕ):ℝ)*(2*π)+π := by
    rw [Nat.cast_sub h]; dsimp [a]; ring
  rw [hr,mul_zero,cos_zero,cos_add_pi]
  have one : cos (((j.val-i.val:ℕ):ℝ)*(2*π))=1 := by simp
  rw [one]; change _=2/(π*a)
  simp only [smul_eq_mul]
  field_simp
  norm_num

def mask (k : ℕ) : Mat k k := fun j i => if i ≤ j then 1 else 0

private theorem sum_reverse {k : ℕ} (j : Fin k) (f : ℕ → ℝ) :
    (∑ i ∈ Iic j, f (j.val-i.val)) = ∑ t ∈ range (j.val+1), f t := by
  calc _ = ∑ i ∈ (Finset.Iic j).map Fin.valEmbedding, f (j.val-i) := by rw [Finset.sum_map]; rfl
       _ = _ := by
         rw [Fin.map_valEmbedding_Iic,← Nat.range_succ_eq_Iic]
         simpa using Finset.sum_range_reflect f (j.val+1)

private theorem harmonic_accumulation (k : ℕ) :
    (∑ i ∈ range k, (1 + Sylvester.harmonicSum (i+1))) = (k+1:ℝ)*Sylvester.harmonicSum k := by
  induction k with
  | zero => simp [Sylvester.harmonicSum]
  | succ k ih =>
    rw [sum_range_succ,ih]
    have hs : Sylvester.harmonicSum (k+1)=Sylvester.harmonicSum k+1/((k:ℝ)+1) := by
      simp [Sylvester.harmonicSum,sum_range_succ]
    rw [hs]; push_cast; field_simp; ring

private theorem row_bound {k : ℕ} (j : Fin k) :
    1 + Sylvester.harmonicSum (j.val+1) ≤ π * ∑ i, mask k j i * gram k j i := by
  classical
  let f (t : ℕ) : ℝ := 1/((t:ℝ)+1)
  have total : ∑ i ∈ Iic j, f (j.val-i.val) = Sylvester.harmonicSum (j.val+1) :=
    sum_reverse j f
  have diag : (∑ i ∈ Iic j, if i=j then (1:ℝ) else 0) = 1 := by simp
  rw [←diag,←total,←Finset.sum_add_distrib]
  have row : (∑ i, mask k j i * gram k j i) = ∑ i ∈ Iic j, gram k j i := by
    rw [← sum_ite_mem_eq (Iic j) _]; simp [mask,ite_mul]
  rw [row,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hij := Finset.mem_Iic.mp hi
  rw [gram_lower hij]
  by_cases h : i=j
  · subst i; simp [f]; field_simp; norm_num
  · rw [if_neg h,zero_add]
    have hp : (i.val:ℝ) ≤ j.val := by exact_mod_cast hij
    dsimp [f]; rw [Nat.cast_sub hij]
    have h₁ : 0 < (j.val:ℝ)-i.val+1 := by linarith
    have h₂ : 0 < 2*((j.val:ℝ)-i.val)+1 := by linarith
    rw [show π*(2/(π*(2*((j.val:ℝ)-i.val)+1)))=2/(2*((j.val:ℝ)-i.val)+1) by
      field_simp]
    apply (div_le_div_iff₀ h₁ h₂).mpr
    linarith

/-- Every uniform operator bound for lower triangular truncation is at least h(k)/π. -/
theorem harmonic_le_triangular {k : ℕ} (hk : 0<k) {b : ℝ} (hb : 0≤b)
    (h : ∀ Y : Mat k k, contraction Y 1 → contraction ((mask k).hadamard Y) b) :
    Sylvester.harmonicSum k/π ≤ b := by
  classical
  let z : Vec k := fun j => ∑ i, mask k j i * gram k j i
  have htotal : (k+1:ℝ)*Sylvester.harmonicSum k ≤ π * ∑ j, z j := by
    rw [← harmonic_accumulation,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    exact sum_le_sum (fun j _ => row_bound j)
  have hsq : ∑ j, z j^2 ≤ b^2*k := by
    simpa [z,Matrix.mulVec,dotProduct,Matrix.hadamard] using
      h (gram k) (test_contraction k) (fun _ => 1)
  have hc : (∑ j, z j)^2 ≤ (k:ℝ)*∑ j, z j^2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=z)
  have sz : ∑ j, z j ≤ k*b := by
    apply le_of_abs_le
    apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) hb)
    rw [sq_abs]
    exact hc.trans (by convert mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k) using 1; ring)
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  have hn : 0≤Sylvester.harmonicSum k := Finset.sum_nonneg (by intros; positivity)
  apply (div_le_iff₀ pi_pos).mpr
  have bound := htotal.trans (mul_le_mul_of_nonneg_left sz pi_pos.le)
  exact (mul_le_mul_iff_right₀ hp).mp (by nlinarith)

/-- One contraction certifies a lower bound on every row sum at once. -/
theorem exists_row_certificate (k : ℕ) : ∃ Y : Mat k k, contraction Y 1 ∧
    ∀ j, 1+Sylvester.harmonicSum (j.val+1) ≤ π*∑ i, mask k j i*Y j i :=
  ⟨gram k,test_contraction k,row_bound⟩

end Paper.TriangularLower
