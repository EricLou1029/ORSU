import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ScalarPrice
open Set
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def halfDiff (K : Set E) : Set E :=
  {h | ∃ x ∈ K, ∃ z ∈ K, h = (2 : ℝ)⁻¹ • (x - z)}

def ambiguity (S : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) (ε : ℝ) : ℝ :=
  sSup (T '' {x | x ∈ S ∧ ‖O x‖ ≤ ε})

/-- Uniform error bound for a decoder at the specified noise radius. -/
def Bounds (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) (ε : ℝ)
    (f : F → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x ∈ K, ∀ e : F, ‖e‖ ≤ ε → |f (O x + e) - T x| ≤ r

def risk [MeasurableSpace F] (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ)
    (ε : ℝ) : ℝ :=
  sInf {r | ∃ f : F → ℝ, Measurable f ∧ Bounds K O T ε f r}

def linearRisk (K : Set E) (O : E →L[ℝ] F) (T : E →L[ℝ] ℝ) (ε : ℝ) : ℝ :=
  sInf {r | ∃ L : F →L[ℝ] ℝ, Bounds K O T ε L r}

end ScalarPrice
