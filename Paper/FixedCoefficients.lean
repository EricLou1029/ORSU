import Paper.FixedFiber

/-! The nullspace lower coefficient and the comparisons in Theorem 11.5. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric Filter PaperGeometry LocalGraph VectorRisk
open scoped RealInnerProductSpace Pointwise Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
variable (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)

def kernelBody (ν : ℝ) := effectiveBody c ν ∩ (projected O) ⁻¹' {0}
def kernelCoefficient (ν : ℝ) := sSup ((fun w => ‖centered O T w‖) '' kernelBody c O ν)

omit [FiniteDimensional ℝ G] in
theorem kernel_max {ν : ℝ} (hν : 0≤ν) :
    ∃ w∈kernelBody c O ν, ‖centered O T w‖=kernelCoefficient c O T ν ∧
      ∀ w'∈kernelBody c O ν, ‖centered O T w'‖≤kernelCoefficient c O T ν := by
  have hc : IsCompact (kernelBody c O ν) := (effective_compact (N:=N) c ν).inter_right
    (isClosed_singleton.preimage (projected O).continuous)
  have hn : (kernelBody c O ν).Nonempty := ⟨0,effective_zero c hν,by simp⟩
  obtain ⟨w,hw,h⟩ := hc.exists_isMaxOn hn (centered O T).continuous.norm.continuousOn
  have hm : IsGreatest ((fun w => ‖centered O T w‖) '' kernelBody c O ν) ‖centered O T w‖ :=
    ⟨mem_image_of_mem _ hw,by rintro _ ⟨z,hz,eq⟩; rw [←eq]; exact h hz⟩
  exact ⟨w,hw,hm.csSup_eq.symm,fun w' hw' => (h hw').trans_eq hm.csSup_eq.symm⟩

theorem coefficient_comparisons {ν : ℝ} (hν : 0≤ν) :
    kernelCoefficient c O T ν≤unrestrictedCoefficient c O T ν ∧
    unrestrictedCoefficient c O T ν≤linearCoefficient c O T ν := by
  constructor
  · obtain ⟨w,hw,hval,_⟩ := kernel_max c O T hν
    have qzero : projected O w=0 := hw.2
    obtain ⟨u,hu,X,hX,hx⟩ := hw.1.1
    let d := (headMap O u,(0:N))
    let z := centered O T w
    have pos : (d,z)∈limitingRelation c O T ν := by
      let p : Witness E F N := (u,X,w.snd)
      have eq : evaluate p=w := by apply WithLp.ofLp_injective 2; exact Prod.ext hx rfl
      refine ⟨p,⟨by simpa using hu,hX,by simpa using hw.1.2⟩,Prod.ext (Prod.ext rfl ?_) ?_⟩
      · change projected O (evaluate p)=0; rw [eq,qzero]
      · exact congrArg (centered O T) eq
    have neg : (d,-z)∈limitingRelation c O T ν := by
      let p : Witness E F N := (u,-X,-w.snd)
      have eq : evaluate p= -w := by apply WithLp.ofLp_injective 2; exact Prod.ext (congrArg Neg.neg hx) rfl
      have xnorm : ‖LocalGraph.residual c.H c.L (-X)‖≤1 := by
        have eqr : LocalGraph.residual c.H c.L (-X) = -LocalGraph.residual c.H c.L X := by ext a; simp [LocalGraph.residual]; abel
        rw [eqr,norm_neg]; exact hX
      refine ⟨p,⟨by simpa using hu,xnorm,by simpa [p] using hw.1.2⟩,Prod.ext (Prod.ext rfl ?_) ?_⟩
      · change projected O (evaluate p)=0; rw [eq,map_neg,qzero,neg_zero]
      · change centered O T (evaluate p)= -z; rw [eq,map_neg]
    obtain ⟨_,_,_,_,hm⟩ := width_certificate (relation_compact c O T ν) (relation_nonempty c O T hν)
    let S := {x : G | (d,x)∈limitingRelation c O T ν}
    have cs : IsCompact S := (relation_compact c O T ν |>.image continuous_snd).of_isClosed_subset
      ((relation_compact c O T ν).isClosed.preimage (continuous_const.prodMk continuous_id)) (fun x hx => ⟨(d,x),hx,rfl⟩)
    obtain ⟨B,hB⟩ := cs.bddAbove_image continuous_norm.continuousOn
    rw [←hval]
    apply le_trans (b:=fiberRadius S) _ (hm d ⟨_,pos⟩)
    apply le_csInf (show {r : ℝ | 0≤r ∧ ∃ b,∀ x∈S,‖b-x‖≤r}.Nonempty from
      ⟨max 0 B,le_max_left _ _,0,fun x hx => by simpa using (hB (mem_image_of_mem _ hx)).trans (le_max_right 0 B)⟩)
    rintro r ⟨_,b,h⟩
    have plus := h z pos
    have minus := h (-z) neg
    have tri := norm_sub_le_norm_sub_add_norm_sub (-z) b z
    rw [norm_sub_rev (-z) b] at tri
    have eq : -z-z= -(2:ℝ) • z := by rw [neg_smul,two_smul]; abel
    rw [eq,norm_smul,Real.norm_eq_abs,show |-(2:ℝ)|=2 by norm_num] at tri
    change ‖z‖≤r; linarith
  · obtain ⟨uv,p,bud,rad,_⟩ := limiting_certificate c O T hν
    obtain ⟨J,h0,hJ⟩ := coefficient_attained c O T hν
    rw [←rad]
    apply csInf_le ⟨0,fun r hr => hr.1⟩
    refine ⟨h0,J uv.2,?_⟩; rintro _ ⟨i,rfl⟩
    have h := bud i
    have hi : evaluate (p i)∈effectiveBody c ν :=
      ⟨⟨(p i).1,by simpa using h.1.1,(p i).2.1,h.1.2.1,rfl⟩,by change ‖(p i).2.2‖≤ν; simpa using h.1.2.2⟩
    have ev : projected O (evaluate (p i))=uv.2 := congrArg Prod.snd h.2
    rw [←ev,norm_sub_rev]; exact hJ _ hi

end Paper.FixedExperiment
