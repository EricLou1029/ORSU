import Paper.NestedCompression
import Paper.NestedNorm
import Paper.LorentzEnvelope

/-! Coordinate restrictions and the flat-vector estimate of Appendix G. -/
noncomputable section
namespace Paper.Lorentz
open ExactLifts Threshold TriangularLower Finset
open scoped Pointwise
variable {n k : ℕ}

private def selectedCodes (R : Fin k ↪o Fin n) :
    ChainCodes ((mask n).submatrix R id) k := by
  classical
  let hits (i : Fin n) := univ.filter (fun t => i ≤ R t)
  let col (i) := if h : (hits i).Nonempty then ((hits i).min' h).val else k
  have entry (i t) : i ≤ R t ↔ col i≤(t : Fin k).val := by
    dsimp only [col]; split_ifs with h
    · constructor
      · intro ht; exact min'_le (hits i) t (mem_filter.mpr ⟨mem_univ _,ht⟩)
      · intro ht
        have hh := (mem_filter.mp (min'_mem (hits i) h)).2
        exact hh.trans (R.monotone (show (hits i).min' h ≤ t from ht))
    · exact iff_of_false (fun ht => h ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩) (Nat.not_le.mpr t.isLt)
  refine ⟨id,col,Function.surjective_id,fun t => ⟨R t,?_⟩,fun j i => ?_⟩
  · have le := (entry (R t) t).mp le_rfl
    have fin : col (R t)<k := le.trans_lt t.isLt
    let q : Fin k := ⟨col (R t),fin⟩
    have h := (entry (R t) q).mpr le_rfl
    exact Nat.le_antisymm le (show t≤q from R.le_iff_le.mp h)
  · change (if i ≤ R j then (1:ℝ) else 0)=_
    simp only [entry,id_eq]

private theorem lengths_selected (R : Fin k ↪o Fin n) (x : Vec k) (t : Fin k) :
    rowLengths (selectedCodes R) x t=|x t| := by
  change Real.sqrt (∑ i, if i.val=t.val then (x i)^2 else 0)=_
  simp only [Fin.val_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true,Real.sqrt_sq_eq_abs]

private theorem abs_mem_iff (x : Vec k) : (fun t => |x t|)∈schurBody (mask k) ↔ x∈schurBody (mask k) := by
  rw [schurBody_eq_factors]
  exact ⟨fun hx => factors_solid _ _ _ hx (by simp),fun hx => factors_solid _ _ _ hx (by simp)⟩

theorem selected_mem_iff (R : Fin k ↪o Fin n) (x : Vec k) :
    x∈schurBody ((mask n).submatrix R id) ↔ x∈schurBody (mask k) := by
  rw [radial_compression (selectedCodes R), show rowLengths (selectedCodes R) x=(fun t => |x t|) from
    funext (lengths_selected R x),abs_mem_iff]

theorem triangle_restrict (R : Fin k ↪o Fin n) {x : Vec n} (h : x∈schurBody (mask n)) :
    (fun t => x (R t))∈schurBody (mask k) :=
  (selected_mem_iff R _).mp (restrict_body _ R.toEmbedding h)

theorem triangle_extend (R : Fin k ↪o Fin n) {x : Vec k} (h : x∈schurBody (mask k)) :
    pad R.toEmbedding x ∈schurBody (mask n) :=
  (row_restrict_iff _ _ _).mp ((selected_mem_iff R _).mpr h)

theorem triangle_flat {k : ℕ} (hk : 0<k) :
    (fun _ : Fin k => Sylvester.harmonicSum k/(Real.pi*Real.sqrt (2*k))) ∈ schurBody (mask k) := by
  classical
  obtain ⟨Y,contract,row⟩ := exists_row_certificate (2*k)
  let a := (Real.sqrt (2*(k:ℝ)))⁻¹
  have denom : 0<Real.sqrt (2*(k:ℝ)) := by positivity
  have ap : 0<a := inv_pos.mpr denom
  let z (j : Fin (2*k)) := ∑ i, mask (2*k) j i*Y j i*a
  have hz : z∈schurBody (mask (2*k)) := by
    rw [schurBody_eq_factors]; refine ⟨Y,(fun _ => a),contract,?_,fun _ => rfl⟩
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_pow,Nat.cast_mul,Nat.cast_ofNat]
    dsimp [a]; rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  let R : Fin k ↪o Fin (2*k) := OrderEmbedding.ofStrictMono
    (fun i => (⟨k+i.val,by omega⟩ : Fin (2*k))) (fun i j h => by change k+i.val<k+j.val; omega)
  have got := triangle_restrict R hz
  rw [schurBody_eq_factors] at got ⊢
  apply factors_solid _ _ _ got
  intro j
  have low := row (R j)
  have hh : Sylvester.harmonicSum k ≤ Sylvester.harmonicSum ((R j).val+1) :=
    harmonic_mono (by change k≤k+j.val+1; omega)
  have le : Sylvester.harmonicSum k/Real.pi ≤ ∑ i, mask (2*k) (R j) i * Y (R j) i :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have pos := harmonic_pos hk
  rw [abs_of_nonneg (div_nonneg pos.le (mul_pos Real.pi_pos denom).le)]
  apply le_trans _ (le_abs_self (z (R j)))
  change _ ≤ ∑ i, mask (2*k) (R j) i*Y (R j) i*a
  rw [←Finset.sum_mul,div_mul_eq_div_div]
  exact mul_le_mul_of_nonneg_right le ap.le

end Paper.Lorentz
