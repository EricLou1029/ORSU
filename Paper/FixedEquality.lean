import Paper.FixedLimits
import Paper.FixedTailConvex

/-! Equality cases of Corollary 11.6, including the zero-coefficient branch. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric Filter PaperGeometry LocalGraph VectorRisk
open scoped Pointwise Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
variable (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N] in
theorem effective_symmetric {ν : ℝ} (w : HilbertPair F N) (hw : w∈effectiveBody c ν) :
    -w∈effectiveBody c ν := by
  obtain ⟨⟨u,hu,X,hX,hz⟩,he⟩ := hw
  refine ⟨⟨-u,by simpa using hu,X,hX,?_⟩,?_⟩
  · change X (-u)= -w.fst; rw [map_neg,hz]
  · change ‖-w.snd‖≤ν; simpa using he

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] in
theorem effective_convex (cv : Convex ℝ (tailSet c)) (ν : ℝ) : Convex ℝ (effectiveBody (N:=N) c ν) := by
  rintro x ⟨hx,hn⟩ y ⟨hy,hm⟩ a b ha hb hab
  refine ⟨cv hx hy ha hb hab,?_⟩
  change ‖a • x.snd+b • y.snd‖≤ν
  calc _ ≤ ‖a • x.snd‖+‖b • y.snd‖ := norm_add_le _ _
       _ ≤ a*ν+b*ν := by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using
                            add_le_add (mul_le_mul_of_nonneg_left hn ha) (mul_le_mul_of_nonneg_left hm hb)
       _ = _ := by rw [←add_mul,hab,one_mul]

theorem scalar_linear_eq_kernel (T : HilbertPair E F →L[ℝ] ℝ) {ν : ℝ} (hν : 0≤ν)
    (hc : Convex ℝ (tailSet c)) : linearCoefficient c O T ν=kernelCoefficient c O T ν := by
  have comp := coefficient_comparisons c O T hν
  apply le_antisymm _ (comp.1.trans comp.2)
  change ScalarPrice.linearRisk (effectiveBody c ν) (projected O) (centered O T) 0 ≤ _
  have eq := ScalarPrice.linearRisk_eq_ambiguity (O:=projected O) (T:=centered O T)
    (effective_compact c ν) ⟨0,effective_zero c hν⟩ (effective_symmetric c) (le_rfl : (0:ℝ)≤0)
  rw [(effective_convex (N:=N) c hc ν).convexHull_eq] at eq
  rw [eq]
  obtain ⟨_,_,_,hm⟩ := kernel_max c O T hν
  apply csSup_le (show ((centered O T) '' {w | w∈effectiveBody c ν ∧ ‖projected O w‖≤0}).Nonempty from
    ⟨_,mem_image_of_mem _ (show (0:HilbertPair F N)∈_ from ⟨effective_zero c hν,by simp⟩)⟩)
  rintro _ ⟨w,⟨hw,hn⟩,rfl⟩
  exact (le_abs_self _).trans (hm w ⟨hw,norm_eq_zero.mp (hn.antisymm (norm_nonneg _))⟩)

theorem surjective_linear_eq_kernel (T : HilbertPair E F →L[ℝ] G) {ν : ℝ} (hν : 0≤ν)
    (hs : Function.Surjective (headMap O)) : linearCoefficient c O T ν=kernelCoefficient c O T ν := by
  have comp := coefficient_comparisons c O T hν
  apply le_antisymm _ (comp.1.trans comp.2)
  have zeroQ (w : HilbertPair F N) : projected O w=0 := by
    obtain ⟨u,hu⟩ := hs (disturbance O w)
    change complement O (disturbance O w)=0; rw [←hu,complement_head]
  obtain ⟨w,_,hval,hm⟩ := kernel_max c O T hν
  apply csInf_le (show BddBelow {r | ∃ J : N →L[ℝ] G, bounds (effectiveBody c ν) (projected O) (centered O T) 0 J r}
    from ⟨0,fun _ ⟨_,h⟩ => h.1⟩)
  exact ⟨0,(norm_nonneg _).trans_eq hval,fun w' hw' _ _ => by simpa using hm w' ⟨hw',zeroQ _⟩⟩

theorem one_dimensional_linear_eq_kernel (T : HilbertPair E F →L[ℝ] G) {ν : ℝ} (hν : 0≤ν)
    (hc : Convex ℝ (tailSet c)) (hdim : Module.finrank ℝ G=1) :
    linearCoefficient c O T ν=kernelCoefficient c O T ν := by
  let e := (stdOrthonormalBasis ℝ G).equiv (stdOrthonormalBasis ℝ ℝ)
    (finCongr (hdim.trans (Module.finrank_self ℝ).symm))
  let S := e.toContinuousLinearEquiv.toContinuousLinearMap.comp T
  have cs (w : HilbertPair F N) : centered O S w=e (centered O T w) := by
    change e (T (includeTail w.fst))-e (T (includeHead (Ellipsoid.pinv (headMap O) (disturbance O w))))=e (_-_)
    rw [map_sub]; rfl
  have eq : kernelCoefficient c O S ν=kernelCoefficient c O T ν := by
    unfold kernelCoefficient; simp_rw [cs,e.norm_map]
  have comp := coefficient_comparisons c O T hν
  apply le_antisymm _ (comp.1.trans comp.2)
  obtain ⟨J,h0,hJ⟩ := coefficient_attained c O S hν
  rw [scalar_linear_eq_kernel c O S hν hc,eq] at h0 hJ
  apply csInf_le (show BddBelow {r | ∃ J : N →L[ℝ] G, bounds (effectiveBody c ν) (projected O) (centered O T) 0 J r}
    from ⟨0,fun _ ⟨_,h⟩ => h.1⟩)
  refine ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp J,h0,?_⟩
  intro w hw noise hn
  have hno : noise=0 := norm_eq_zero.mp (hn.antisymm (norm_nonneg _))
  subst noise; rw [add_zero]
  change ‖e.symm (J (projected O w))-centered O T w‖≤_
  rw [←e.norm_map, map_sub,e.apply_symm_apply,←cs,norm_sub_rev]
  exact hJ _ hw

variable [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G] [BorelSpace G]

theorem equality_consequences (T : HilbertPair E F →L[ℝ] G) {ν : ℝ} (hν : 0≤ν)
    (hdet : (headMap O).toLinearMap.ker≤(headMap T).toLinearMap.ker)
    (he : linearCoefficient c O T ν=kernelCoefficient c O T ν) :
    unrestrictedCoefficient c O T ν=kernelCoefficient c O T ν ∧
    (0<kernelCoefficient c O T ν →
      Tendsto (fun δ => linearRisk (c.K δ) O T (ν*δ)/risk (c.K δ) O T (ν*δ)) (𝓝[>] 0) (𝓝 1)) ∧
    (kernelCoefficient c O T ν=0 → ∀ δ, 0<δ → 2*δ<c.gap →
      linearRisk (c.K δ) O T (ν*δ)=0 ∧ risk (c.K δ) O T (ν*δ)=0) := by
  have cs := coefficient_comparisons c O T hν
  have eq := (cs.2.trans_eq he).antisymm cs.1
  refine ⟨eq,?_,?_⟩
  · intro hpos
    have ll := linear_limit c O T hdet hν
    have ul := unrestricted_limit c O T hdet hν
    rw [he] at ll; rw [eq] at ul
    have div := ll.div ul hpos.ne'
    rw [div_self hpos.ne'] at div
    apply div.congr'; filter_upwards [self_mem_nhdsWithin] with δ hd
    change (_/δ)/(_/δ)=_; rw [div_div_div_cancel_right₀ (ne_of_gt (hd : 0<δ))]
  · intro hzero δ hd hg
    have hU := finite_linear_upper c O T hdet hν hd hg
    rw [he,hzero,mul_zero] at hU
    have lo : 0≤linearRisk (c.K δ) O T (ν*δ) := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
    have un : 0≤risk (c.K δ) O T (ν*δ) := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
    exact ⟨hU.antisymm lo,((risk_le_linearRisk (c.compact δ) O T _).trans hU).antisymm un⟩

end Paper.FixedExperiment
