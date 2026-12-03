import Paper.JointLossSums
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The spread obstruction for the separation ratio in §4. -/
noncomputable section
namespace Paper.JointLoss
open Real Finset
theorem energy_le_log_spread {n : ℕ} (g : Fin (n+1) → ℝ) (hp : ∀ i, 0<g i) (hm : Monotone g) :
    energy g ≤ 1+2*log (g (Fin.last n)/g 0) := by
  rw [energy_eq g hp hm,log_div (hp _).ne' (hp _).ne']
  gcongr
  let f := fun i => log (g i)
  have telescope : (∑ i : Fin n, (f i.succ-f i.castSucc))=f (Fin.last n)-f 0 := by
    rw [sum_sub_distrib]
    linarith only [Fin.sum_univ_succ f,Fin.sum_univ_castSucc f]
  rw [←telescope,mul_sum]
  apply sum_le_sum
  intro i _
  have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos (div_pos (hp i.castSucc) (hp i.succ)))
  rw [Real.log_pow,log_div (hp _).ne' (hp _).ne'] at h
  dsimp [f]
  linarith
end Paper.JointLoss
