import Paper.FixedNormalizedState

/-! Appendix J's finite-radius lower bound for unrestricted estimators. -/
noncomputable section
namespace Paper.FixedExperiment
open Set ScalarPrice PaperGeometry LocalGraph
open scoped RealInnerProductSpace

variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace N] [MeasurableSpace G]
variable (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)

omit [FiniteDimensional ℝ G] in
theorem finite_unrestricted_lower {κ δ ν : ℝ} (hk : 1≤κ) (hν : 0≤ν) (hδ : 0<δ) (hg : 2*δ<c.gap)
    (nonempty : ∃ a : E, ‖a‖=c.M)
    (bound : ∀ Y : E →L[ℝ] F, ‖LocalGraph.residual c.H c.L Y‖≤κ*c.gap*‖Y‖) :
    δ*kernelCoefficient c O T ν / finiteFactor κ (correction c O ν δ) (δ/c.gap) ≤
      VectorRisk.risk (c.K δ) O T (ν*δ) := by
  obtain ⟨w,hw,attain,_⟩ := kernel_max c O T hν
  obtain ⟨a,X,rx,am,hit⟩ := boundary_representation c nonempty hw.1.1
  let z := w.fst
  let e := w.snd
  let d₀ := correction c O ν δ
  let H := finiteFactor κ d₀ (δ/c.gap)
  let L := 1+κ*d₀
  let P := Ellipsoid.pinv (headMap O)
  let h := -P (disturbance O w)
  have mp := c.amplitude_pos
  have gp := c.gap_pos
  have dpos : 0≤d₀ := by dsimp [d₀,correction]; positivity
  have h1 : 1≤H := finiteFactor_one hk dpos
  have hp : 0<H := zero_lt_one.trans_le h1
  have coef : 0<δ/H := div_pos hδ hp
  have sz := tail_norm c hw.1.1
  have se : ‖e‖≤ν := hw.1.2
  have r : ‖disturbance O w‖≤‖tailMap O‖*(c.M/c.gap)+ν := by
    change ‖tailMap O z+e‖≤_
    exact (norm_add_le _ _).trans (add_le_add (((tailMap O).le_opNorm _).trans (mul_le_mul_of_nonneg_left sz (norm_nonneg _))) se)
  have shift : ‖δ • h‖≤c.M*d₀ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ,show ‖h‖=‖P (disturbance O w)‖ from norm_neg _]
    apply (mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left r (norm_nonneg _))) hδ.le).trans_eq
    dsimp [d₀,correction,P]; field_simp
  let B (s : ℝ) := H⁻¹ • (L • a+s • (δ • h))
  let state (s : ℝ) : HilbertPair E F := WithLp.toLp 2 (B s,δ • (H⁻¹ • (s • z)))
  have mem (s : ℝ) (hs : |s|=1) : state s∈c.K δ := by
    have mm := normalized_state c hk dpos hδ hg bound rx am shift s hs
    change WithLp.toLp 2 (B s,δ • (H⁻¹ • (s • X a)))∈c.K δ at mm
    rwa [hit] at mm
  let mid : HilbertPair E F := (δ/H) • WithLp.toLp 2 (h,z)
  have hm : mid∈halfDiff (c.K δ) := by
    refine ⟨state 1,mem 1 (by norm_num),state (-1),mem (-1) (by norm_num),?_⟩
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · change (δ/H) • h=(2:ℝ)⁻¹ • (B 1-B (-1)); dsimp [B]; module
    · change (δ/H) • z=(2:ℝ)⁻¹ • (δ • (H⁻¹ • (1 • z))-δ • (H⁻¹ • ((-1:ℝ) • z))); module
  have kernel : disturbance O w=projector O (disturbance O w) := by
    apply sub_eq_zero.mp; exact (show projected O w=0 from hw.2)
  have oh : headMap O h= -(disturbance O w) := by
    change headMap O (-(Ellipsoid.pinv (headMap O) (disturbance O w)))=_
    rw [map_neg,Ellipsoid.apply_pinv]; exact congrArg Neg.neg kernel.symm
  have obs : O mid=(δ/H) • (-e) := by
    change O ((δ/H) • WithLp.toLp 2 (h,z))=_
    rw [map_smul,split_apply,oh]; change _ • (-(tailMap O z+e)+tailMap O z)=_; congr 1; abel
  have no : ‖O mid‖≤ν*δ := by
    rw [obs,norm_smul,Real.norm_eq_abs,abs_of_pos coef,norm_neg]
    have scale : δ/H≤δ := (div_le_iff₀ hp).mpr (by simpa using mul_le_mul_of_nonneg_left h1 hδ.le)
    simpa [mul_comm] using mul_le_mul scale se (norm_nonneg _) hδ.le
  have tar : T mid=(δ/H) • centered O T w := by
    change T ((δ/H) • WithLp.toLp 2 (h,z))=_
    rw [map_smul,split_apply]
    change _ • (headMap T (-(P (disturbance O w)))+tailMap T z)=_ • (tailMap T z-headMap T (P (disturbance O w)))
    rw [map_neg]; module
  have result := VectorRisk.ambiguity_le_vector_risk (c.compact δ) O T hm no
  rw [tar,norm_smul,Real.norm_eq_abs,abs_of_pos coef,attain] at result
  change δ*kernelCoefficient c O T ν/H≤_
  exact (show δ*kernelCoefficient c O T ν/H=δ/H*kernelCoefficient c O T ν by ring).le.trans result
end Paper.FixedExperiment
