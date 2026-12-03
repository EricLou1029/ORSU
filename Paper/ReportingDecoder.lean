import Paper.OptimalMultiplierSelection

/-! Borel dependence of the minimax decoder, allowing changes of rank. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Ellipsoid
variable {X : Type*} [MeasurableSpace X] {n m p : ℕ}
local instance opMeasurable (i j : ℕ) : MeasurableSpace (Space i →L[ℝ] Space j) := borel _
local instance opBorel (i j : ℕ) : BorelSpace (Space i →L[ℝ] Space j) := ⟨rfl⟩

theorem measurable_compose {i j k : ℕ} {f : X → Space j →L[ℝ] Space k}
    {g : X → Space i →L[ℝ] Space j} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => (f x).comp (g x) :=
  continuous_compose.measurable.comp (hf.prodMk hg)

theorem measurable_quadraticDecoder (W : X → Endom n) (O : X → Space n →L[ℝ] Space m)
    (T : X → Space n →L[ℝ] Space p) (a b : X → ℝ) (mw : Measurable W) (mo : Measurable O)
    (mt : Measurable T) (ma : Measurable a) (mb : Measurable b) :
    Measurable fun x => quadraticDecoder (a x • W x) (O x) (T x) (b x) := by
  have adj : Measurable fun x => (O x).adjoint := ContinuousLinearMap.adjoint.continuous.measurable.comp mo
  have gram := measurable_compose adj mo
  unfold quadraticDecoder normalOperator
  exact measurable_compose mt (measurable_compose
    (measurable_pinv.comp ((ma.smul mw).add (mb.smul gram))) (mb.smul adj))
end Paper.Reporting
