import Paper.TargetSelection
import Mathlib.Topology.Order.Compact

/-! Spectral selection over an arbitrary compact positive operator family, used in §10. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ}

def familyCosts (Q : Set (Endom n)) {q : ℕ} (U : Space q →ₗᵢ[ℝ] Space n) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ H ∈ Q, (s • H - U.toContinuousLinearMap.comp U.toContinuousLinearMap.adjoint).IsPositive}

def familyEigenvalue (Q : Set (Endom n)) (hQ : ∀ H ∈ Q, H.IsPositive) (k : Fin n) (H : Q) :=
  eigenvalue H.val (hQ _ H.property).isSymmetric k

/-- A compact positive family containing a positive multiple of the identity
selects a minimizing rank-k target at any maximizing operator. -/
theorem family_selection (Q : Set (Endom n)) (hcomp : IsCompact Q)
    (hQ : ∀ H ∈ Q, H.IsPositive) {r : ℝ} (hr : 0 < r)
    (hi : r • ContinuousLinearMap.id ℝ (Space n) ∈ Q) (k : Fin n) :
    let eig := familyEigenvalue Q hQ k
    let cost := fun U : Space (k.val+1) →ₗᵢ[ℝ] Space n => sInf (familyCosts Q U)
    ∃ H : Q, (∀ A : Q, eig A ≤ eig H) ∧ 0 < eig H ∧
      ∀ (v : Fin n → Space n) (fr : OrderedFrame H.val v (fun j => familyEigenvalue Q hQ j H)),
        cost (leadingColumns fr.1 k) = (eig H)⁻¹ ∧ IsLeast (Set.range cost) (eig H)⁻¹ := by
  intro eig cost
  let A : Q := ⟨_,hi⟩
  let : Nonempty Q := ⟨A⟩
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hcomp
  have cont : Continuous eig := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro B C
    rw [NNReal.coe_one,one_mul]
    change dist (eig B) (eig C) ≤ dist (B : Endom n) (C : Endom n)
    rw [Real.dist_eq,dist_eq_norm]
    exact orderedFrame_weyl (canonical_frame B.val (hQ _ B.property).isSymmetric)
      (canonical_frame C.val (hQ _ C.property).isSymmetric) k
  obtain ⟨H,_,hm⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set Q).Nonempty) cont.continuousOn
  have maxH (B : Q) : eig B ≤ eig H := hm (mem_univ B)
  have fr := canonical_frame A.val (hQ _ A.property).isSymmetric
  have pos : 0 < eig H := by
    have he := fr.2.2 k
    let z := ((hQ _ A.property).isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin) k
    change r • z = eig A • z at he
    have comm := congrArg (fun u => ⟪z,u⟫) he
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,
      show ‖z‖ = 1 from fr.1.norm_eq_one k,one_pow,mul_one] at comm
    exact (hr.trans_eq comm).trans_le (maxH A)
  refine ⟨H,maxH,pos,?_⟩
  intro v fr
  have existsCost (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) : (familyCosts Q U).Nonempty := by
    refine ⟨r⁻¹,inv_nonneg.mpr hr.le,_,hi,?_⟩
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    exact id_dominates_columns U
  have lower (U : Space (k.val+1) →ₗᵢ[ℝ] Space n) : (eig H)⁻¹ ≤ cost U := by
    apply le_csInf (existsCost U)
    rintro s ⟨hs,B,hB,hd⟩
    let b : Q := ⟨B,hB⟩
    have cu := cutoff_of_dominates (scaled_frame (canonical_frame B (hQ _ hB).isSymmetric) hs) k U hd
    have val : 1 ≤ s*eig H := cu.trans (mul_le_mul_of_nonneg_left (maxH b) hs)
    exact (inv_le_iff_one_le_mul₀ pos).mpr (by simpa [mul_comm] using val)
  let U := leadingColumns fr.1 k
  have feasible : (eig H)⁻¹ ∈ familyCosts Q U := by
    refine ⟨inv_nonneg.mpr pos.le,H.val,H.property,?_⟩
    apply dominates_leading ((hQ H.val H.property).smul_of_nonneg (inv_nonneg.mpr pos.le))
      (scaled_frame fr (inv_nonneg.mpr pos.le)) k
    change 1 ≤ (eig H)⁻¹*eig H
    rw [inv_mul_cancel₀ pos.ne']
  have eq := le_antisymm (csInf_le (show BddBelow (familyCosts Q U) from ⟨0,fun _ h => h.1⟩) feasible) (lower U)
  exact ⟨eq,⟨⟨U,eq⟩,fun _ ⟨U,he⟩ => he ▸ lower U⟩⟩

end Paper.Target

