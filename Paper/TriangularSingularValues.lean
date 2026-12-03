import Paper.TriangularModes
import Paper.HarmonicFactor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The ordered singular values and the nuclear-norm harmonic lower bound of §9. -/
noncomputable section
namespace Paper.TriangularModes
open ScalarPrice ExactLifts TriangularLower Matrix Real Finset
open scoped RealInnerProductSpace
variable {n : ℕ}

theorem rightMode_nonzero (j : Fin n) : rightMode j≠0 := by
  intro zero
  let i : Fin n := ⟨0,(Nat.zero_le _).trans_lt j.isLt⟩
  have e := congrArg (fun x : Space n => x i) zero
  simp only [rightMode,WithLp.ofLp_toLp,PiLp.zero_apply,cosine,i,Nat.cast_zero] at e
  have h := angle_bounds j
  have pos : 0<cos ((0+1/2)*angle j) := cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],by linarith [h.2]⟩
  exact pos.ne' e

theorem singularValues_eq (j : Fin n) : (mask n).toEuclideanLin.singularValues j = sigma j := by
  let T := (mask n).toEuclideanLin
  let dim : Module.finrank ℝ (Space n)=n := finrank_euclideanSpace_fin
  have found (l : Fin n) : ∃ i : Fin n, T.singularValues i=sigma l := by
    obtain ⟨fw,bk⟩ := singular_pair l
    have e : Module.End.HasEigenvector (T.adjoint.comp T) ((sigma l)^2) (rightMode l) := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,rightMode_nonzero l⟩
      change T.adjoint (T (rightMode l))=_
      rw [show T (rightMode l)=_ from fw,map_smul,show T.adjoint (leftMode l)=_ from bk,smul_smul,pow_two]
    obtain ⟨i,eq⟩ := T.isSymmetric_adjoint_comp_self.exists_eigenvalues_eq dim (Module.End.hasEigenvalue_of_hasEigenvector e)
    refine ⟨i,(sq_eq_sq₀ (T.singularValues_nonneg _) (sigma_pos l).le).mp ?_⟩
    rw [T.sq_singularValues_fin dim i]; exact eq
  choose idx hi using found
  have inc : StrictMono idx := by
    intro i l il
    by_contra! h
    have p := T.singularValues_antitone (show (idx l).val≤(idx i).val from h)
    rw [hi,hi] at p
    exact (sigma_strict il).not_ge p
  rw [inc.eq_id] at hi
  exact hi j

/-- Same formula written with the denominator 4n+2 used in the manuscript. -/
theorem triangular_singular_values (j : Fin n) :
    (mask n).toEuclideanLin.singularValues j =
      1/(2*sin ((2*(j:ℝ)+1)*π/(4*(n:ℝ)+2))) := by
  have half : angle j/2=(2*(j:ℝ)+1)*π/(4*(n:ℝ)+2) := by unfold angle; field_simp; ring
  rw [singularValues_eq,sigma,half,one_div]

theorem singular_lower (j : Fin n) :
    (2*(n:ℝ)+1)/π * (1/(2*(j:ℝ)+1)) ≤ (mask n).toEuclideanLin.singularValues j := by
  rw [singularValues_eq]
  have p := (angle_bounds j).1
  have s := Real.sin_le (show 0≤angle j/2 by linarith)
  have l : (angle j)⁻¹≤sigma j := inv_anti₀ (inv_pos.mp (sigma_pos j)) (by linarith)
  apply le_trans _ l
  unfold angle
  have q : (2*(n:ℝ)+1) ≠ 0 := by positivity
  field_simp; ring_nf; exact le_rfl

theorem nuclear_lower (hn : 0<n) :
    Sylvester.harmonicSum n/π ≤ (2*(n:ℝ)+1)/(π*n)*(∑ i : Fin n, 1/(2*(i:ℝ)+1)) ∧
    (2*(n:ℝ)+1)/(π*n)*(∑ i : Fin n, 1/(2*(i:ℝ)+1)) ≤
      (∑ i : Fin n, (mask n).toEuclideanLin.singularValues i)/n := by
  let p := (n:ℝ)
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  constructor
  · rw [Sylvester.harmonicSum,←Fin.sum_univ_eq_sum_range (fun i => 1/((i:ℝ)+1)),
       sum_div,mul_sum]
    apply sum_le_sum; intro i _
    have pos : 0<(2*(i:ℝ)+1) := by positivity
    have ip : 0<((i:ℝ)+1) := by positivity
    field_simp
    nlinarith [pi_pos,mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) n),mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) i.val)]
  · rw [le_div_iff₀ hp]
    calc _ = ∑ i : Fin n, (2*(n:ℝ)+1)/π*(1/(2*(i:ℝ)+1)) := by rw [←mul_sum]; field_simp
         _ ≤ _ := sum_le_sum (fun i _ => singular_lower i)
end Paper.TriangularModes
