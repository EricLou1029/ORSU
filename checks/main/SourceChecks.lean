import Paper

set_option autoImplicit false
noncomputable section
namespace FreshEarly
open Paper ScalarPrice Set Real
open scoped RealInnerProductSpace ENNReal

private theorem enumerate {s : ℕ} (P : Fin s → Prop) :
    ∃ t : ℕ, ∃ f : Fin t ↪ Fin s, ∀ j, j ∈ range f ↔ P j := by
  classical
  let iso := (Fintype.equivFin {j // P j}).symm
  let f := iso.toEmbedding.trans (Function.Embedding.subtype P)
  refine ⟨_, f, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact (iso i).property
  · intro h
    exact ⟨iso.symm ⟨j,h⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨j,h⟩)⟩

open ExactLifts SpectralRecovery Threshold NoiseWindow

/-- Construct all finite index sets. Expose all seven comparisons in 5.1–5.3
as well as the two exact endpoints. Quantification over p and m comes after
the spectral objects. No caller-supplied spectrum splitting or spectral estimate. -/
theorem full_spectral_laws {n : ℕ} (A : Endom n) (k : Fin n) (hA : A.IsPositive)
    (v : Fin n → Space n) (a : Fin n → ℝ) (hv : OrderedFrame A v a)
    (δ M η : ℝ) (hd : 0 ≤ δ) (hM : 0 ≤ M) (hη : 0 ≤ η) :
    ∃ r s : ℕ, ∃ idx : Fin r ⊕ Fin s ≃ Fin n,
    (∀ i, idx (.inl i) ≤ k) ∧ (∀ j, k < idx (.inr j)) ∧
    ∃ t : ℕ, ∃ deep : Fin t ↪ Fin s,
    (∀ j, j ∈ range deep ↔ a (idx (.inr j)) < a k - 2*δ) ∧
    ∃ w : ℕ, ∃ win : Fin w ↪ Fin t,
    (∀ j, j ∈ range win ↔ a k-a (idx (.inr (deep j))) ≤ δ*(1+η⁻¹)) ∧
    let B : Mat t r := fun j i =>
      (a k - a (idx (.inr (deep j)))) /
        ((a k-a (idx (.inr (deep j)))) + (a (idx (.inl i))-a k))
    let q := if 0<δ ∧ 0<M ∧ 0<t then ‖schurMultiplier B‖ else 1
    let qw := if η=0 then q else if 1≤η then 1 else
      if 0<δ ∧ 0<M ∧ 0<w then ‖schurMultiplier (B.submatrix win id)‖ else 1
    let K := covarianceClass A k δ M
    let g := fun z : ℝ => 1 + log (log (exp 1 + z))
    ∀ p : ℕ, 0<p → ∀ m : ℕ,
    let f := fun z : ℝ => √(min (min (p:ℝ) (1+log ((m:ℝ)+1))) (g z))
    let b := fun z : ℝ => √(min (p:ℝ) (g z))
    0<CubeRecovery.lowerConstant ∧ 0<priceConstant ∧
    ENNReal.ofReal (CubeRecovery.lowerConstant*f q) ≤ noiselessPrice m p K ∧
    noiselessPrice m p K ≤ allNoisePrice m p K ∧ allNoisePrice m p K ≤ ENNReal.ofReal (priceConstant*f q) ∧
    ENNReal.ofReal (CubeRecovery.lowerConstant*f qw) ≤ normalizedPrice m p K (η*M) ∧
    normalizedPrice m p K (η*M) ≤ ENNReal.ofReal ((priceConstant+1)*f qw) ∧
    (m=0 → noiselessPrice m p K=1 ∧ allNoisePrice m p K=1 ∧ normalizedPrice m p K (η*M)=1) ∧
    (1≤η → normalizedPrice m p K (η*M)=1) ∧
    (ENNReal.ofReal (CubeRecovery.lowerConstant*b q) ≤ (⨆ l, noiselessPrice l p K)) ∧
    ((⨆ l, noiselessPrice l p K) ≤ (⨆ l, allNoisePrice l p K)) ∧
    ((⨆ l, allNoisePrice l p K) ≤ ENNReal.ofReal (priceConstant*b q)) ∧
    (ENNReal.ofReal (CubeRecovery.lowerConstant*b qw) ≤ (⨆ l, normalizedPrice l p K (η*M))) ∧
    ((⨆ l, normalizedPrice l p K (η*M)) ≤ ENNReal.ofReal ((priceConstant+1)*b qw)) ∧
    (1 ≤ η → (⨆ l, normalizedPrice l p K (η*M))=1) := by
  classical
  obtain ⟨r,s,idx,left,right⟩ := DeepOuter.exists_ref_indices k
  obtain ⟨t,ds,dspec⟩ := enumerate (fun j : Fin s => a (idx (.inr j)) < a k - 2*δ)
  obtain ⟨w,ws,wspec⟩ := enumerate (fun j : Fin t => a k - a (idx (.inr (ds j))) ≤ δ*(1+η⁻¹))
  refine ⟨r,s,idx,left,right,t,ds,dspec,w,ws,wspec,?_⟩
  intro B q qw K g p hp m f b
  obtain ⟨c1,c2,lo,mid,hi,lw,uw,z,h⟩ := theorem_5_1 (m:=m) hA hv k idx left right hd hM hη hp ds dspec ws (fun _ _ => wspec)
  obtain ⟨lx,mx,ux⟩ := proposition_5_2 hA hv k idx left right hd hM hp ds dspec
  obtain ⟨ly,uy,hy⟩ := proposition_5_3 hA hv k idx left right hd hM hη hp ds dspec ws (fun _ _ => wspec)
  exact ⟨c1,c2,lo,mid,hi,lw,uw,z,h,lx,mx,ux,ly,uy,hy⟩

#print axioms full_spectral_laws
end FreshEarly
