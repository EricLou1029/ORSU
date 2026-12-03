import Paper.TwoLevelFeasible
import Paper.FiberRisk

/-! The full-state experiment of the two-level benchmark in Section 3 and Appendix C. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice
open scoped RealInnerProductSpace

/-- The exact risk and an attaining rule, with the stated choice between zero
and least squares, using the minimum gain of the actual observation on V. -/
theorem full_state_benchmark {n m : ℕ} (V : Submodule ℝ (Space (n+1))) {a b δ M ε : ℝ}
    (hb : 0≤b) (hδ : 0≤δ) (hg : 2*δ<a-b) (hM : 0<M) (hε : 0≤ε)
    (k : Fin (n+1)) (rank : k.val<Module.finrank ℝ V) (two : 2≤Module.finrank ℝ V)
    (O : Space (n+1) →L[ℝ] Space m) (rows : ∀ y,O (O.adjoint y)=y) (less : m<n+1) :
    let K := covarianceClass (nominal V a b) k δ M
    let s := gain (restricted V O)
    let d := sine δ (a-b)
    let R := if s=0 then M else min M (secondRadius M d ε s)
    let D := if s=0 ∨ M≤secondRadius M d ε s then 0 else lsDecoder V O
    let I := ContinuousLinearMap.id ℝ (Space (n+1))
    VectorRisk.risk K O I ε=R ∧ VectorRisk.linearRisk K O I ε=R ∧
      VectorRisk.bounds K O I ε D R := by
  let K := covarianceClass (nominal V a b) k δ M
  let s := gain (restricted V O)
  let d := sine δ (a-b)
  let R := if s=0 then M else min M (secondRadius M d ε s)
  let D : Space m →L[ℝ] Space (n+1) := if s=0 ∨ M≤secondRadius M d ε s then 0 else lsDecoder V O
  let I := ContinuousLinearMap.id ℝ (Space (n+1))
  change VectorRisk.risk K O I ε=R ∧ VectorRisk.linearRisk K O I ε=R ∧ VectorRisk.bounds K O I ε D R
  have hd : 0≤d := (half_angle hδ hg).1
  obtain ⟨v,uv,sv,normeq,floor⟩ := smallest_singular (restricted V O) (by omega)
  change ‖O v‖=s at sv
  have hs : 0≤s := sv ▸ norm_nonneg _
  have hs1 : s≤1 := by
    rw [←sv]; exact (O.le_opNorm _).trans (by simpa [show ‖(v:Space (n+1))‖=1 from uv] using row_contraction O rows)
  have hc : IsCompact K := covarianceClass_compact
  have hdif : halfDiff K=slab V M d := (halfDiff_hull V hb hδ hg hM.le k rank two).1
  have zero : VectorRisk.bounds K O I ε (0:Space m →L[ℝ] Space (n+1)) M := by
    refine ⟨hM.le,fun x hx _ _ => ?_⟩; simpa [I] using hx.1
  have lb : R≤VectorRisk.risk K O I ε := by
    by_cases ze : s=0
    · let z := M • (v:Space (n+1))
      have zo : O z=0 := by simp [z,norm_eq_zero.mp (sv.trans ze)]
      have zn : ‖z‖=M := by simp [z,norm_smul,abs_of_pos hM,show ‖(v:Space (n+1))‖=1 from uv]
      have zm : z∈halfDiff K := by
        rw [hdif]; refine ⟨zn.le,?_⟩
        have eq : Vᗮ.starProjection (v:Space (n+1))=0 := by
          rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr v.property,sub_self]
        simpa [z,eq] using mul_nonneg hM.le hd
      have h := VectorRisk.ambiguity_le_vector_risk hc O I zm (by simpa [zo] using hε)
      change ‖z‖≤_ at h; simpa [R,ze,zn] using h
    · obtain ⟨z,hz,ho,zn⟩ := lower_witness V O rows less (lt_of_le_of_ne hs (Ne.symm ze)) hs1 hM.le hd hε v uv sv normeq floor
      have h := VectorRisk.ambiguity_le_vector_risk hc O I (hdif ▸ hz) ho
      change ‖z‖≤_ at h; simpa [R,ze,zn] using h
  have rule : VectorRisk.bounds K O I ε D R := by
    by_cases ze : s=0
    · simpa [D,R,ze] using zero
    by_cases sat : M≤secondRadius M d ε s
    · simpa [D,R,ze,sat,min_eq_left sat] using zero
    have h := least_squares_bounds V O rows hM.le hd hε (lt_of_le_of_ne hs (Ne.symm ze)) hs1 floor (K:=K) (fun x hx => by
      have v := (compatible_states V hb hδ hg k rank (M:=M)) ▸ (show x∈covarianceClass (nominal V a b) k δ M from hx)
      exact v.2.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left v.1 hd))
    simpa [D,R,ze,sat,min_eq_right (le_of_not_ge sat)] using h
  have up : VectorRisk.linearRisk K O I ε≤R := csInf_le
    ⟨0,fun _ ⟨_,bnd⟩ => bnd.1⟩ ⟨D,rule⟩
  have comp := VectorRisk.risk_le_linearRisk hc O I ε
  exact ⟨le_antisymm (comp.trans up) lb,le_antisymm up (lb.trans comp),rule⟩
end Paper.TwoLevel
