import Mathlib.Tactic.NormNum

namespace Paper.Sylvester.BetaCertificate
def roundCoeff (i y : ℕ) := (y*(2*i+1)+(2*i+1))/(2*i+2)

def strictNat {α : Type} (x : ℕ) (f : ℕ → α) := match x with
  | 0 => f 0
  | k+1 => f (k+1)

theorem strictNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : strictNat x f=f x := by
  cases x <;> rfl

def accumulate : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | k+1, i, y, total => strictNat (roundCoeff i y) fun next =>
      strictNat (total+y*y) fun sum => accumulate k (i+1) next sum

def precision : ℕ := 10^16

-- Integer arithmetic only. The rounded coefficients dominate the exact
-- coefficients by the preceding induction, on the first 1,000 summands.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem prefix_check :
    1000000000*accumulate 1000 0 precision 0 < 3265003081*precision^2 := by decide +kernel

end Paper.Sylvester.BetaCertificate
