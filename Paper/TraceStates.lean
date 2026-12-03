import Paper.TraceProjector

/-! The covariance class in terms of rank-constrained trace maximizers. -/
noncomputable section
namespace Paper.TraceCutoff
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A C : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem leading_rank (on : Orthonormal ℝ v) (k : Fin n) :
    Module.finrank ℝ (leadingSpan v k)=k.val+1 := by
  have h := finrank_span_eq_card (on.linearIndependent.comp
    (Subtype.val : Iic k → Fin n) Subtype.val_injective)
  calc _ = Fintype.card (Iic k) := by
         change Module.finrank ℝ ↥(Submodule.span ℝ (v '' Iic k))=_
         rw [Set.image_eq_range]; exact h
       _ = _ := by
         rw [← Nat.card_eq_fintype_card,← Finset.coe_Iic]
         change Nat.card ↥(Finset.Iic k)=_
         rw [Nat.card_eq_fintype_card,Fintype.card_coe,Fin.card_Iic]

theorem leading_trace (hf : OrderedFrame C v a) (k : Fin n) :
    LinearMap.trace ℝ (Space n) ((leadingSpan v k).starProjection.comp C).toLinearMap=
      ∑ i∈Finset.Iic k,a i := by
  apply (trace_characterization hf k _ (leading_rank hf.1 k)).2.mpr
  constructor
  · apply Submodule.span_le.mpr; rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨i,le_of_not_gt (fun h => hi.not_ge (hf.2.1 h.le)),rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨i,hf.2.1 hi,rfl⟩

/-- The variational formula and all maximizing orthogonal projectors. -/
theorem orthogonal_projector_maximum (hf : OrderedFrame C v a) (k : Fin n) :
    IsGreatest {t : ℝ | ∃ P : Endom n, IsStarProjection P ∧
      Module.finrank ℝ P.range=k.val+1 ∧ LinearMap.trace ℝ (Space n) (P.comp C).toLinearMap=t}
      (∑ i∈Finset.Iic k,a i) ∧
    ∀ P : Endom n, IsStarProjection P → Module.finrank ℝ P.range=k.val+1 →
      (LinearMap.trace ℝ (Space n) (P.comp C).toLinearMap=∑ i∈Finset.Iic k,a i ↔
        above v a (a k)≤P.range ∧ P.range≤atLeast v a (a k)) := by
  have proj (P : Endom n) (hp : IsStarProjection P) : P=P.range.starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp hp).choose_spec
  constructor
  · constructor
    · refine ⟨(leadingSpan v k).starProjection,isStarProjection_starProjection,?_,leading_trace hf k⟩
      exact (congrArg (fun U : Submodule ℝ (Space n) => Module.finrank ℝ U) (Submodule.range_starProjection (leadingSpan v k))).trans (leading_rank hf.1 k)
    · rintro _ ⟨P,hp,dim,rfl⟩
      simpa only [←proj P hp] using (trace_characterization hf k P.range dim).1
  · intro P hp dim
    simpa only [←proj P hp] using (trace_characterization hf k P.range dim).2

theorem state_iff_trace_witness (hC : C.IsPositive) (hf : OrderedFrame C v a)
    (k : Fin n) (x : Space n) :
    (∃ w c, OrderedFrame C w c ∧ x∈leadingSpan w k) ↔
      ∃ S : Submodule ℝ (Space n), Module.finrank ℝ S=k.val+1 ∧ x∈S ∧
        LinearMap.trace ℝ (Space n) (S.starProjection.comp C).toLinearMap=∑ i∈Finset.Iic k,a i := by
  constructor
  · rintro ⟨w,c,hw,hx⟩
    have same : c=a := by
      funext i; exact sub_eq_zero.mp (by simpa using orderedFrame_weyl hw hf i)
    subst c
    exact ⟨leadingSpan w k,leading_rank hw.1 k,hx,leading_trace hw k⟩
  · rintro ⟨S,dim,hx,maximal⟩
    apply (union_leading_spaces_eq hC hf k x).mpr
    exact (atLeast_mem_iff hf.1 _ _).mp (((trace_characterization hf k S dim).2.mp maximal).2 hx)

theorem covarianceClass_trace_iff (k : Fin n) (δ M : ℝ) (x : Space n) :
    x∈covarianceClass A k δ M ↔ ‖x‖≤M ∧ ∃ (C : Endom n) (hC : C.IsPositive), ‖C-A‖≤δ ∧
      ∃ S : Submodule ℝ (Space n), Module.finrank ℝ S=k.val+1 ∧ x∈S ∧
        LinearMap.trace ℝ (Space n) (S.starProjection.comp C).toLinearMap=
          ∑ i∈Finset.Iic k,hC.toLinearMap.isSymmetric.eigenvalues finrank_euclideanSpace_fin i := by
  have frame (C : Endom n) (hC : C.IsPositive) :
      OrderedFrame C (hC.toLinearMap.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin)
        (hC.toLinearMap.isSymmetric.eigenvalues finrank_euclideanSpace_fin) :=
    ⟨(hC.toLinearMap.isSymmetric.eigenvectorBasis _).orthonormal,
      hC.toLinearMap.isSymmetric.eigenvalues_antitone _,hC.toLinearMap.isSymmetric.apply_eigenvectorBasis _⟩
  constructor
  · rintro ⟨hm,C,hC,d,v,a,hf,hx⟩
    exact ⟨hm,C,hC,d,(state_iff_trace_witness hC (frame C hC) k x).mp
      ⟨v,a,hf,(mem_leadingSpan_iff hf.1 k x).mpr hx⟩⟩
  · rintro ⟨hm,C,hC,d,hx⟩
    obtain ⟨v,a,hf,mem⟩ := (state_iff_trace_witness hC (frame C hC) k x).mpr hx
    exact ⟨hm,C,hC,d,v,a,hf,(mem_leadingSpan_iff hf.1 k x).mp mem⟩

/-- Projection of the covariance/projector/state witness relation, as in (2.1). -/
theorem covarianceClass_projector_iff (k : Fin n) (δ M : ℝ) (x : Space n) :
    x∈covarianceClass A k δ M ↔ ‖x‖≤M ∧ ∃ (C : Endom n) (hC : C.IsPositive), ‖C-A‖≤δ ∧
      ∃ P : Endom n, IsStarProjection P ∧ Module.finrank ℝ P.range=k.val+1 ∧ P x=x ∧
        LinearMap.trace ℝ (Space n) (P.comp C).toLinearMap=
          ∑ i∈Finset.Iic k,hC.toLinearMap.isSymmetric.eigenvalues finrank_euclideanSpace_fin i := by
  rw [covarianceClass_trace_iff]
  constructor
  · rintro ⟨hm,C,hC,d,S,dim,hx,eq⟩
    exact ⟨hm,C,hC,d,S.starProjection,isStarProjection_starProjection,
      (congrArg (fun U : Submodule ℝ (Space n) => Module.finrank ℝ U) (Submodule.range_starProjection S)).trans dim,Submodule.starProjection_eq_self_iff.mpr hx,eq⟩
  · rintro ⟨hm,C,hC,d,P,hp,dim,hx,eq⟩
    have same : P=P.range.starProjection := (isStarProjection_iff_eq_starProjection_range.mp hp).choose_spec
    exact ⟨hm,C,hC,d,P.range,dim,⟨x,hx⟩,by simpa only [←same] using eq⟩
end Paper.TraceCutoff
