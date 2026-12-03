import Paper.Extension
import Paper.GraphRealization
import ScalarPrice.Geometry
import ScalarPrice.Borel

/-! Exact support-function formula for scalar recovery with jointly constrained
data and target discrepancies, §13. The disturbance parameter ranges over one
convex set, and enters both the observation and the target. -/
noncomputable section
namespace Paper
open Set ScalarPrice VectorRisk PaperGeometry
open scoped RealInnerProductSpace
variable {E D F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def coupledClass (K : Set E) (G : Set D) : Set (HilbertPair E D) :=
  {q | q.fst ∈ K ∧ q.snd ∈ G}

def coupledObservation (O : E →L[ℝ] F) (U : D →L[ℝ] F) : HilbertPair E D →L[ℝ] F :=
  O.comp (WithLp.fstL 2 ℝ E D) + U.comp (WithLp.sndL 2 ℝ E D)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
private theorem coupled_hull {K : Set E} {G : Set D} (cg : Convex ℝ G) :
    convexHull ℝ (coupledClass K G) = coupledClass (convexHull ℝ K) G := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.toLinearEquiv
  have eq (S : Set E) : coupledClass S G = L.toLinearMap '' (S ×ˢ G) := by
    ext p
    constructor
    · exact fun h => ⟨(p.fst,p.snd),h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact h
  rw [eq,← L.toLinearMap.image_convexHull,convexHull_prod,cg.convexHull_eq,eq]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
private theorem coupled_halfDiff {K : Set E} {G : Set D} (cg : Convex ℝ G)
    (sg : ∀ d ∈ G, -d ∈ G) : halfDiff (coupledClass K G) = coupledClass (halfDiff K) G := by
  ext p
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    refine ⟨⟨a.fst,ha.1,b.fst,hb.1,rfl⟩,?_⟩
    have h := cg ha.2 (sg _ hb.2) (a := (2:ℝ)⁻¹) (b := (2:ℝ)⁻¹)
      (by norm_num) (by norm_num) (by norm_num)
    change (2:ℝ)⁻¹ • (a.snd-b.snd) ∈ G
    simpa [smul_sub,sub_eq_add_neg] using h
  · rintro ⟨⟨a,ha,b,hb,hp⟩,hg⟩
    refine ⟨WithLp.toLp 2 (a,p.snd),⟨ha,hg⟩,WithLp.toLp 2 (b,-p.snd),⟨hb,sg _ hg⟩,?_⟩
    apply WithLp.ofLp_injective 2
    apply Prod.ext hp
    change p.snd = (2:ℝ)⁻¹ • (p.snd - -p.snd)
    module

/-- The original algebraic disturbance can have arbitrary dimension. Choosing
D as the observation/target product and U as the first coordinate gives the support formula (13.4). -/
theorem coupled_discrepancy_price [MeasurableSpace F] [BorelSpace F]
    {K : Set E} {G : Set D} (hk : IsCompact K) (nk : K.Nonempty) (sk : ∀ x ∈ K, -x ∈ K)
    (dk : halfDiff K = convexHull ℝ K) (hg : IsCompact G) (ng : G.Nonempty)
    (cg : Convex ℝ G) (sg : ∀ d ∈ G, -d ∈ G) (O : E →L[ℝ] F) (U : D →L[ℝ] F)
    (l : E) (b : D) {ε : ℝ} (he : 0 ≤ ε) :
    let P := coupledClass K G
    let A := coupledObservation O U
    let t := WithLp.toLp 2 (l,b)
    let cost := fun z : F => support (convexHull ℝ K) (l-O.adjoint z) +
      support G (b-U.adjoint z) + ε*‖z‖
    IsLeast (range cost) (ScalarPrice.risk P A (innerSL ℝ t) ε) ∧
      ∀ z : F, cost z = ScalarPrice.risk P A (innerSL ℝ t) ε →
        Bounds P A (innerSL ℝ t) ε (innerSL ℝ z) (cost z) := by
  let P := coupledClass K G
  let A := coupledObservation O U
  let t := WithLp.toLp 2 (l,b)
  have cp : IsCompact P := by
    have h := (hk.prod hg).image (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.continuous
    exact h.of_isClosed_subset ((hk.isClosed.preimage (WithLp.fstL 2 ℝ E D).continuous).inter
      (hg.isClosed.preimage (WithLp.sndL 2 ℝ E D).continuous)) (fun p hp => ⟨(p.fst,p.snd),hp,rfl⟩)
  obtain ⟨x,hx⟩ := nk
  obtain ⟨d,hd⟩ := ng
  have np : P.Nonempty := ⟨WithLp.toLp 2 (x,d),hx,hd⟩
  have sp : ∀ p ∈ P, -p ∈ P := fun p hp => ⟨sk _ hp.1,sg _ hp.2⟩
  have de : halfDiff P = convexHull ℝ P := by dsimp only [P]; rw [coupled_halfDiff cg sg,dk,coupled_hull cg]
  have same : ScalarPrice.risk P A (innerSL ℝ t) ε = ScalarPrice.linearRisk P A (innerSL ℝ t) ε := by
    rw [risk_eq_ambiguity cp np he,linearRisk_eq_ambiguity cp np sp he,de]
  have eq (z : F) : support (convexHull ℝ P) (t-A.adjoint z) =
      support (convexHull ℝ K) (l-O.adjoint z)+support G (b-U.adjoint z) := by
    have split (p : HilbertPair E D) : ⟪t-A.adjoint z,p⟫ =
        ⟪l-O.adjoint z,p.fst⟫ + ⟪b-U.adjoint z,p.snd⟫ := by
      rw [inner_sub_left,inner_sub_left,inner_sub_left,A.adjoint_inner_left,
        O.adjoint_inner_left,U.adjoint_inner_left]
      change (⟪l,p.fst⟫ + ⟪b,p.snd⟫) - ⟪z,O p.fst + U p.snd⟫ = _
      rw [inner_add_right]; ring
    obtain ⟨p,hp,ep,bp⟩ := support_hull_max cp np (t-A.adjoint z)
    obtain ⟨a,ha,ea,ba⟩ := support_hull_max hk ⟨x,hx⟩ (l-O.adjoint z)
    obtain ⟨w,hw,ew,bw⟩ := support_hull_max hg ⟨d,hd⟩ (b-U.adjoint z)
    rw [cg.convexHull_eq] at ew
    rw [ep,ea,ew,split]
    apply le_antisymm (add_le_add (ba _ hp.1) (bw _ hp.2))
    have h := bp (WithLp.toLp 2 (a,w)) ⟨ha,hw⟩
    rw [split,split] at h
    exact h
  constructor
  · have h := scalarRisk_isLeast_support cp np sp A t he
    simp_rw [eq] at h
    exact same.symm ▸ h
  · intro z _
    exact (scalar_bounds_iff_support cp np sp A t z he).mpr (by rw [eq])

end Paper
