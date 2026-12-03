import Paper.CodimensionClipping
import Paper.GaussianComparison

/-! Deterministic correction of a clipped vector back into the subspace. -/
noncomputable section
namespace Paper.Codimension
open Set ScalarPrice Target Moment
open scoped Pointwise
variable {n m d p : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem corrected_clipping (N : Space m →ₗᵢ[ℝ] Space n) (Q : Space n →L[ℝ] Y)
    (kerQ : Q.toLinearMap.ker=N.toLinearMap.range)
    {C : Set (Space n)} (hc : Convex ℝ C) (hs : IsClosed C) (h0 : C ∈ nhds 0)
    (hsym : ∀ x ∈ C, -x ∈ C) (solid : ∀ x ∈ C, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) → y ∈ C)
    (z : Fin d → Space n) (φ : Fin d → Space n →L[ℝ] ℝ) (hz : ∀ i, z i ∈ C)
    (hq : ∀ x, ∑ i,φ i x • Q (z i)=Q x)
    (A : Space n →L[ℝ] Space p) {B L : ℝ} (hB : ∀ x ∈ C, ‖A x‖ ≤ B)
    (hL : ∀ x ∈ C, x ∈ N.toLinearMap.range → ‖A x‖ ≤ L)
    {t : ℝ} (ht : 0 < t) {σ : Space n} (hσ : ∀ i, 0 ≤ σ i) (hm : σ ∈ C)
    (u : Space m) (a : Space n) (ha : ∀ i, |a i| ≤ t*σ i) :
    let r := N u-a
    ‖A (N u)‖ ≤ L*t + (L+B)*(∑ i, |φ i r|) + ‖A r‖ := by
  intro r
  let l := ∑ i, φ i r • z i
  let k := ∑ i, |φ i r|
  let y := a+l
  have hk : 0 ≤ k := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hk' : 0 < t+k := add_pos_of_pos_of_nonneg ht hk
  have inC : t⁻¹ • a ∈ C := solid σ hm _ (fun i => by
    change |t⁻¹ * a i| ≤ |σ i|
    rw [abs_mul,abs_of_pos (inv_pos.mpr ht),abs_of_nonneg (hσ i),←div_eq_inv_mul,div_le_iff₀ ht]
    simpa [mul_comm] using ha i)
  have ga : gauge C a ≤ t := gauge_le_of_mem ht.le
    ⟨_,inC,show t • t⁻¹ • a=a by rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]⟩
  have sz (i) : gauge C (φ i r • z i) ≤ |φ i r| := by
    apply gauge_le_of_mem (abs_nonneg _)
    by_cases hi : 0 ≤ φ i r
    · exact ⟨_,hz i,by rw [abs_of_nonneg hi]⟩
    · exact ⟨_,hsym _ (hz i),by change |φ i r| • (-z i)=_; simp [abs_of_neg (lt_of_not_ge hi)]⟩
  have gl : gauge C l ≤ k := (gauge_sum_le hc (absorbent_nhds_zero h0) _ _).trans
    (Finset.sum_le_sum (fun i _ => sz i))
  have gy : gauge C y ≤ t+k := (gauge_add_le hc (absorbent_nhds_zero h0) _ _).trans (add_le_add ga gl)
  have yn : (t+k)⁻¹ • y ∈ C := by
    rw [←hs.closure_eq,←gauge_le_one_iff_mem_closure hc h0,gauge_smul_of_nonneg (inv_nonneg.mpr hk'.le)]
    change (t+k)⁻¹ * gauge C y ≤ 1
    rwa [←div_eq_inv_mul,div_le_one hk']
  have ql : Q l=Q r := by simpa [l] using hq r
  have qnu : Q (N u)=0 := by change N u ∈ Q.toLinearMap.ker; rw [kerQ]; exact ⟨u,rfl⟩
  have qy : y ∈ N.toLinearMap.range := by
    rw [←kerQ]; change Q (a+l)=0
    rw [map_add,ql,show r=N u-a from rfl,map_sub,qnu,zero_sub,add_neg_cancel]
  have ay := hL _ yn (N.toLinearMap.range.smul_mem _ qy)
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk'),←div_eq_inv_mul,div_le_iff₀ hk'] at ay
  have al : ‖A l‖ ≤ B*k := by
    change ‖A (∑ i,φ i r • z i)‖ ≤ _
    rw [map_sum]
    apply (norm_sum_le _ _).trans
    rw [show B*k=∑ i,B*|φ i r| from Finset.mul_sum ..]
    apply Finset.sum_le_sum
    intro i _
    rw [map_smul,norm_smul,Real.norm_eq_abs,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _ (hz i)) (abs_nonneg _)
  have eq : N u=y-l+r := by dsimp [y,r]; abel
  have norm := calc
    ‖A (N u)‖ = ‖A y-A l+A r‖ := by rw [eq,map_add,map_sub]
    _ ≤ ‖A y-A l‖+‖A r‖ := norm_add_le _ _
    _ ≤ (‖A y‖+‖A l‖)+‖A r‖ := add_le_add (norm_sub_le _ _) le_rfl
  change ‖A (N u)‖ ≤ L*t+(L+B)*k+‖A r‖
  linarith only [norm,ay,al]
end Paper.Codimension
