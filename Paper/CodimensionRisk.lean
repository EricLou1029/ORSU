import Paper.CodimensionDataBody
import Paper.RecoveryTransfer

/-! Transfer of finite-codimension extension to deterministic noise at every radius. -/
noncomputable section
namespace Paper.Codimension
open Set Metric ScalarPrice Target Moment
open scoped Pointwise
variable {n m p : ℕ}

theorem body_recovery (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p)
    {C : Set (Space n)} (hC : IsCompact C) (hc : Convex ℝ C) (hn : C ∈ nhds 0)
    (solid : ∀ x ∈ C, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) → y ∈ C)
    (hv : Convex ℝ (coordinateSquares C)) {ε B : ℝ} (hε : 0 ≤ ε) (hb : 0 ≤ B)
    (bound : ∀ x ∈ C, ‖O x‖ ≤ ε → ‖T x‖ ≤ B) :
    ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds C O T ε L
      (min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((m:ℝ)+1)))*B) := by
  let e := splitData n m
  let X := (ContinuousLinearMap.fst ℝ (Space n) (Space m)).comp e.toContinuousLinearMap
  let Y := (ContinuousLinearMap.snd ℝ (Space n) (Space m)).comp e.toContinuousLinearMap
  let D := O.comp X + ε • Y
  let U := T.comp X
  let N := kernelCoordinates D
  let d := Module.finrank ℝ D.toLinearMap.ker
  let K := dataBody C m
  have hr : N.toLinearMap.range=D.toLinearMap.ker := kernelCoordinates_range D
  obtain ⟨compact,conv,int,sol,squares⟩ := dataBody_geometry hC hc hn solid hv m
  have hN (u : Space d) (hu : N u ∈ K) : ‖(U.comp N.toContinuousLinearMap) u‖ ≤ B := by
    have zero : D (N u)=0 := (SetLike.ext_iff.mp hr (N u)).mp ⟨u,rfl⟩
    change O (X (N u))+ε • Y (N u)=0 at zero
    have hx : ‖Y (N u)‖ ≤ 1 := mem_closedBall_zero_iff.mp hu.2
    apply bound (X (N u)) hu.1
    rw [eq_neg_of_add_eq_zero_left zero,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hε]
    simpa using mul_le_mul_of_nonneg_left hx hε
  obtain ⟨W,fix,bds⟩ := extension_on_body N (U.comp N.toContinuousLinearMap) compact conv (fun x hx =>
    sol x hx (-x) (by simp)) int sol squares hb hN
  have same : D.toLinearMap.ker ≤ (U-W).toLinearMap.ker := by
    rintro x hx
    obtain ⟨u,rfl⟩ := hr.symm ▸ hx
    change U (N u)-W (N u)=0
    rw [fix]; exact sub_self _
  obtain ⟨L,hL⟩ := VectorRisk.factor_on_kernel D.toLinearMap (U-W).toLinearMap same
  have rank : n+m-d ≤ m := by
    have r := D.toLinearMap.finrank_range_add_finrank_ker
    rw [finrank_euclideanSpace_fin] at r
    have r' := D.toLinearMap.range.finrank_le
    rw [finrank_euclideanSpace_fin] at r'
    change _+d=n+m at r
    omega
  have cmp : min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((n+m-d:ℕ)+1:ℝ))) ≤
      min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((m:ℝ)+1))) := by
    apply min_le_min le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    apply add_le_add le_rfl
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right rank 1)
  refine ⟨L,?_,?_⟩
  · positivity
  · intro x hx y hy
    let g := ε⁻¹ • y
    have rep : ε • g=y := by
      by_cases hz : ε=0
      · have yy : y=0 := norm_le_zero_iff.mp (hz ▸ hy)
        simp [g,hz,yy]
      · simp [g,smul_smul,hz]
    have gn : ‖g‖ ≤ 1 := by
      rcases hε.eq_or_lt with hz|hz
      · simp [g,←hz]
      · rw [show g=ε⁻¹ • y from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),←div_eq_inv_mul,div_le_one hz]
        exact hy
    let v := e.symm (x,g)
    have ev : e v=(x,g) := e.apply_symm_apply _
    have xv : X v=x := congrArg Prod.fst ev
    have yv : Y v=g := congrArg Prod.snd ev
    have vk : v ∈ K := show e v ∈ C ×ˢ closedBall (0 : Space m) 1 by
      rw [ev]; exact ⟨hx,mem_closedBall_zero_iff.mpr gn⟩
    have val := hL v
    change L (O (X v)+ε • Y v)=T (X v)-W v at val
    rw [xv,yv,rep] at val
    rw [val,sub_sub_cancel_left,norm_neg]
    exact (bds _ vk).trans (mul_le_mul_of_nonneg_right cmp hb)
end Paper.Codimension
