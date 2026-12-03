import Paper
open Paper ScalarPrice Set Matrix MeasureTheory ProbabilityTheory
open Paper.ExactLifts
open scoped Pointwise RealInnerProductSpace BigOperators ENNReal
noncomputable section
namespace FreshMiddle

theorem nonsymmetric_fibers {n m p : ℕ} {K : Set (Space n)}
    (compact : IsCompact K) (inhabited : K.Nonempty)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p)
    {ε : ℝ} (he : 0 ≤ ε) :
    VectorRisk.risk K O T ε = sSup ((fun y => VectorRisk.fiberRadius
      (T '' {x | x ∈ K ∧ ‖y-O x‖≤ε})) '' (O '' K + Metric.closedBall 0 ε)) := by
  rw [← VectorRisk.feasible_data_eq K O T ε]
  exact VectorRisk.risk_eq_sup_fiberRadius compact inhabited O T he

theorem scalar_attainment {n : ℕ} {K : Set (Space n)} (hc : IsCompact K)
    (hn : K.Nonempty) (symm : ∀ x ∈ K, -x ∈ K) (star : StarConvex ℝ 0 K)
    (h : halfDiff K = convexHull ℝ K) (m) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    ∃ L : Space m →L[ℝ] ℝ, ∀ x ∈ K, ∀ e : Space m, ‖e‖ ≤ ε →
      ‖L (O x + e) - T x‖ ≤ risk K O T ε := by
  obtain ⟨L,x⟩ := (ScalarPrice.exact_scalar_linearization_price hc hn symm star).2.2.2.mpr h m O T ⟨ε,he⟩
  exact ⟨L,x.2⟩

theorem arbitrary_plane_family {n : ℕ} (H : Set (Submodule ℝ (Space n)))
    (hn : H.Nonempty) (hw : ∀ W ∈ H, Module.finrank ℝ (Space n ⧸ W)=1)
    (v : Space n) (hv : v ∈ convexHull ℝ (Paper.HyperplaneEnergy.familyBalls H)) :
    ∃ W ∈ H, ∃ V ∈ H, ∃ x ∈ W, ∃ y ∈ V, v=x+y ∧ ‖x‖^2+‖y‖^2<1 :=
  Paper.HyperplaneEnergy.hyperplane_family_strict_energy hn hw hv

theorem capped_minimum {n : ℕ} (B : Endom n) (β γ : ℝ) (u : Space n)
    (positive : B.IsPositive) (cap : (β • ContinuousLinearMap.id ℝ (Space n)-B).IsPositive)
    (unit : ‖u‖=1) (smallest : IsLeast {z : ℝ | Module.End.HasEigenvalue B.toLinearMap z ∧ 0<z} γ)
    (small : ‖B u‖ ≤ γ) :
    IsLeast {t : ℝ | ∃ J : Endom n, J.IsPositive ∧
      (β • ContinuousLinearMap.id ℝ (Space n) - J).IsPositive ∧ J u = 0 ∧ ‖J-B‖=t} ‖B u‖ :=
  PaperGeometry.exact_capped_completion B β u positive cap unit
    (fun z eig zpos => small.trans (smallest.2 ⟨eig,zpos⟩))

theorem threshold_from_source {s r : ℕ} (hs : 0<s) (g : Vec s) (a : Vec r)
    (hg : ∀ j, 0<g j) (ha : ∀ i, 0≤a i) (zeroCol : ∃ i, a i=0) :
    ∃ D : Mat s r, (∀ j i, D j i=0 ∨ D j i=1) ∧ (∃ i₀, ∀ j, D j i₀=1) ∧
      (∀ j l, Paper.Threshold.support D j ⊆ Paper.Threshold.support D l ∨
          Paper.Threshold.support D l ⊆ Paper.Threshold.support D j) ∧
      ‖Paper.Threshold.schurMultiplier (Paper.Threshold.cauchy g a)-Paper.Threshold.schurMultiplier D‖≤3 ∧
      (1/4 : ℝ) • schurBody D ⊆ schurBody (Paper.Threshold.cauchy g a) ∧
      schurBody (Paper.Threshold.cauchy g a) ⊆ (4:ℝ) • schurBody D := by
  obtain ⟨i, hi⟩ := zeroCol
  obtain ⟨b,ones,c,dist,inc,rev,_⟩ := Paper.Threshold.threshold_structure g a hg ha ⟨0,hs⟩ i hi
  exact ⟨_,b,⟨i,ones⟩,c,dist,inc,rev⟩

#print axioms nonsymmetric_fibers
#print axioms scalar_attainment
#print axioms arbitrary_plane_family
#print axioms capped_minimum
#print axioms threshold_from_source
end FreshMiddle
