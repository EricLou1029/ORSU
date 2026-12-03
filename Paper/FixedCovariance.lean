import Paper.FixedExperiment
import Paper.LocalGraphFrame

/-! The spectrally defined covariance geometry as a fixed-experiment chart. -/
noncomputable section
namespace Paper.FixedExperiment
open Set PaperGeometry LocalGraph ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

/-- Nominal eigencoordinates carry the actual Kδ to a local graph geometry. -/
def covarianceGeometry (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (k j : Fin n) (idx : ι ⊕ κ ≃ Fin n)
    (hi : ∀ i,idx (.inl i) ≤ k) (hj : ∀ i,j ≤ idx (.inr i)) (hkj : k<j)
    {M : ℝ} (hM : 0<M) (hg : a j<a k) : Geometry (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) where
  H := coordDiag fun i : ι => a (idx (.inl i))
  L := coordDiag fun j : κ => a (idx (.inr j))
  M := M
  gap := a k-a j
  amplitude_pos := hM
  gap_pos := sub_pos.mpr hg
  separation := coordinate_gap _ _ (fun i => hf.2.1 (hi i)) (fun y => hf.2.1 (hj y))
  K := fun δ => frameSplit hf.1 idx '' covarianceClass A k δ M
  compact := fun _ => covarianceClass_compact.image (frameSplit hf.1 idx).continuous
  amplitude := by rintro δ _ ⟨x,hx,rfl⟩; rw [LinearIsometryEquiv.norm_map]; exact hx.1
  graph := by
    intro δ hδ dg u z hn
    let e := frameSplit hf.1 idx
    have mem (p) : p∈e '' covarianceClass A k δ M ↔ e.symm p∈covarianceClass A k δ M := by
      constructor
      · rintro ⟨x,hx,rfl⟩; rwa [e.symm_apply_apply]
      · intro h; exact ⟨e.symm p,h,e.apply_symm_apply _⟩
    have h := state_inclusions hA hf k j idx hi hj hkj hδ dg u z hn
    exact ⟨fun hz => (mem _).mpr (h.1 hz),fun hs => h.2 ((mem _).mp hs)⟩

variable {S V N G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem bounds_image (e : S ≃ₗᵢ[ℝ] V) (K : Set S) (O : S →L[ℝ] N) (T : S →L[ℝ] G)
    (ε : ℝ) (D : N → G) (r : ℝ) :
    VectorRisk.bounds (e '' K) (O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) ε D r ↔ VectorRisk.bounds K O T ε D r := by
  constructor
  · rintro ⟨h,pos⟩; refine ⟨h,fun x hx y hy => ?_⟩
    simpa using pos (e x) (mem_image_of_mem _ hx) y hy
  · rintro ⟨h,pos⟩; refine ⟨h,?_⟩; rintro _ ⟨x,hx,rfl⟩ y hy
    simpa using pos x hx y hy

theorem linearRisk_image (e : S ≃ₗᵢ[ℝ] V) (K : Set S) (O : S →L[ℝ] N) (T : S →L[ℝ] G)
    (ε : ℝ) : VectorRisk.linearRisk (e '' K) (O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) ε = VectorRisk.linearRisk K O T ε := by
  unfold VectorRisk.linearRisk; congr 1; ext r; simp only [mem_ofPred_eq,bounds_image]

theorem risk_image [MeasurableSpace N] [MeasurableSpace G] (e : S ≃ₗᵢ[ℝ] V)
    (K : Set S) (O : S →L[ℝ] N) (T : S →L[ℝ] G) (ε : ℝ) :
    VectorRisk.risk (e '' K) (O.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap) ε = VectorRisk.risk K O T ε := by
  unfold VectorRisk.risk; congr 1; ext r; simp only [mem_ofPred_eq,bounds_image]

end Paper.FixedExperiment
