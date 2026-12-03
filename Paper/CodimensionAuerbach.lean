import Paper.MomentRecovery
import Mathlib.Topology.Instances.Matrix

/-! A determinant-maximizing quotient basis with unit lifts and unit coordinate functionals. -/
noncomputable section
namespace Paper.Codimension
open Set ScalarPrice Target
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem quotient_coordinates (Q : Space n →L[ℝ] Y) (onto : Function.Surjective Q)
    {C : Set (Space n)} (hc : IsCompact C) (h0 : C ∈ nhds 0) :
    ∃ (z : Fin (Module.finrank ℝ Y) → Space n) (φ : Fin (Module.finrank ℝ Y) → Space n →L[ℝ] ℝ),
      (∀ i, z i ∈ C) ∧ (∀ x ∈ C, ∀ i, |φ i x| ≤ 1) ∧
      (∀ x : Space n, ∑ i, φ i x • Q (z i) = Q x) := by
  classical
  let I := Fin (Module.finrank ℝ Y)
  let b := (stdOrthonormalBasis ℝ Y).toBasis
  let det := fun v : I → Space n => b.det (fun i => Q (v i))
  have cont : Continuous det := by
    have h : Continuous (fun u : I → Y => b.det u) := by
      simp only [Module.Basis.det_apply]
      exact continuous_id.matrix_det.comp b.continuous_toMatrix
    exact h.comp (continuous_pi (fun i => Q.continuous.comp (continuous_apply i)))
  let D : Set (I → Space n) := Set.univ.pi (fun _ => C)
  have cp : IsCompact D := isCompact_univ_pi (fun _ => hc)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp h0
  choose y hy using fun i : I => onto (b i)
  let a := fun i => r/(2*(1+‖y i‖))
  have apos (i) : 0 < a i := div_pos hr (by positivity)
  let ys := fun i => a i • y i
  have hym : ys ∈ D := by
    intro i _
    apply hball
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (apos i)]
    have h := div_mul_cancel₀ r (show 2*(1+‖y i‖)≠0 by positivity)
    change a i*(2*(1+‖y i‖))=r at h
    nlinarith only [h,apos i,mul_nonneg (apos i).le (norm_nonneg (y i))]
  have nonzero : det ys ≠ 0 := by
    change b.det (fun i => Q (a i • y i)) ≠ 0
    simp_rw [map_smul,hy]
    rw [b.det.map_smul_univ,b.det_self]
    exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (apos i).ne')) one_ne_zero)
  obtain ⟨z,hz,hm⟩ := cp.exists_isMaxOn ⟨ys,hym⟩ cont.abs.continuousOn
  have pos : 0 < |det z| := (abs_pos.mpr nonzero).trans_le (hm hym)
  let v := fun i => Q (z i)
  obtain ⟨li,span⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp pos))
  let b' := Module.Basis.mk li span.ge
  let φ := fun i => ((b'.coord i).toContinuousLinearMap).comp Q
  refine ⟨z,φ,fun i => hz i trivial,?_,fun x => ?_⟩
  swap
  · simpa [φ,b',Module.Basis.coord_apply] using b'.sum_repr (Q x)
  intro x hx i
  have upd : Function.update z i x ∈ D := by
    intro j _
    by_cases hj : j=i
    · simpa [hj] using hx
    · simpa [Function.update_of_ne hj] using hz j trivial
  have hh := hm upd
  have repl := DFunLike.congr_fun (b.det_smul_mk_coord_eq_det_update li span.ge i) (Q x)
  change det z * φ i x = b.det (Function.update (fun i => Q (z i)) i (Q x)) at repl
  have id : (fun j => Q ((Function.update z i x) j)) = Function.update (fun j => Q (z j)) i (Q x) := by
    funext j; by_cases hj : j=i <;> simp [hj]
  change |b.det (fun j => Q ((Function.update z i x) j))| ≤ |det z| at hh
  rw [id,←repl,abs_mul] at hh
  exact le_of_mul_le_mul_left (hh.trans_eq (mul_one _).symm) pos

end Paper.Codimension
