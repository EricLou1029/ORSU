import Paper.NestedRadial
import Mathlib.Analysis.Convex.Gauge

/-! Exact radial compression of a Schur body with nested supports. -/
noncomputable section
namespace Paper.Threshold
open ScalarPrice ExactLifts Matrix Set
open scoped Pointwise
variable {s r k : ℕ} {D : Mat s r}

private theorem forward_mask (c : ChainCodes D k) (U : Mat s k) (V : Mat r k) (Y : Mat s r)
    (hu : ∀ j t, U j t≠0 → c.row j=t) (hv : ∀ i t, V i t≠0 → c.col i=t.val) :
    (TriangularLower.mask k).hadamard (Uᵀ*Y*V)=Uᵀ*(D.hadamard Y)*V := by
  ext t u
  simp only [hadamard_apply,Matrix.mul_apply,transpose_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases a : U j t=0
  · simp [a]
  by_cases b : V i u=0
  · simp [b]
  have hm : TriangularLower.mask k t u=D j i := by
    rw [c.pattern,hu j t a,hv i u b]; rfl
  rw [hm]; ring

private theorem reverse_mask (c : ChainCodes D k) (U : Mat s k) (V : Mat r k) (Y : Mat k k)
    (hu : ∀ j t, U j t≠0 → c.row j=t) (hv : ∀ i t, V i t≠0 → c.col i=t.val) :
    D.hadamard (U*Y*Vᵀ)=U*((TriangularLower.mask k).hadamard Y)*Vᵀ := by
  ext j i
  simp only [hadamard_apply,Matrix.mul_apply,transpose_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro t _
  by_cases a : U j t=0
  · simp [a]
  by_cases b : V i u=0
  · simp [b]
  have hm : TriangularLower.mask k t u=D j i := by
    rw [c.pattern,hu j t a,hv i u b]; rfl
  rw [hm]; ring

private theorem dir_entry (p : Fin r → ℕ) (w : Vec r) (i : Fin r) (t : Fin k)
    (h : blockMatrix p w i t≠0) : p i=t.val := by
  by_contra hn; exact h (by simp [blockMatrix,hn])

def rowLengths (c : ChainCodes D k) (z : Vec s) : Vec k := radii (fun j => (c.row j).val) z

/-- Membership of the full Hilbert-block body is equivalent to membership
of its vector of block lengths in the scalar triangular body. -/
theorem radial_compression (c : ChainCodes D k) (z : Vec s) :
    z∈schurBody D ↔ rowLengths c z∈schurBody (TriangularLower.mask k) := by
  classical
  simp only [schurBody_eq_factors]
  let p := fun j : Fin s => (c.row j).val
  let U : Mat s k := blockMatrix p (directions (k:=k) p z)
  have hU : contraction U 1 := block_contraction p _ (block_dir z)
  have hU' (j t) (h : U j t≠0) : c.row j=t := Fin.ext (dir_entry p (directions (k:=k) p z) j t h)
  constructor
  · rintro ⟨Y,d,hY,hd,he⟩
    let V : Mat r k := blockMatrix c.col (directions (k:=k) c.col d)
    let q : Vec k := radii c.col d
    have hV : contraction V 1 := block_contraction _ _ (block_dir d)
    have hV' (i t) (h : V i t≠0) : c.col i=t.val := dir_entry _ _ _ _ h
    have matchd : (D.hadamard Y)*ᵥ(V*ᵥq)=z := by
      funext j; rw [←he j]
      change (∑ i, D j i*Y j i*((V*ᵥq) i))=_
      apply Finset.sum_congr rfl; intro i _
      by_cases h : c.col i<k
      · rw [show (V*ᵥq) i=d i from block_restore c.col d i h]
      · have hn : ¬c.col i≤(c.row j).val := by have := (c.row j).isLt; omega
        simp [c.pattern,hn]
    refine ⟨Uᵀ*Y*V,q,contraction_mul (contraction_mul (contraction_transpose hU) hY) hV,
      (radii_energy_le c.col d).trans hd,?_⟩
    have eq : ((TriangularLower.mask k).hadamard (Uᵀ*Y*V))*ᵥq=rowLengths c z := by
      rw [forward_mask c U V Y hU' hV',←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,matchd]
      exact block_project p z
    exact congrFun eq
  · rintro ⟨Y,d,hY,hd,he⟩
    choose pick hp using c.cols
    have inj : Function.Injective pick := fun x y h => Fin.ext ((hp x).symm.trans ((congrArg c.col h).trans (hp y)))
    let V : Mat r k := fun i t => if i=pick t then 1 else 0
    have vp (i t) (h : V i t≠0) : c.col i=t.val := by
      by_cases hi : i=pick t
      · rw [hi,hp]
      · exact (h (by simp [V,hi])).elim
    have vtv : Vᵀ*V=(1:Mat k k) := by
      ext u t
      rw [Matrix.mul_apply]
      change (∑ i, (if i=pick u then 1 else 0)*(if i=pick t then 1 else 0) : ℝ)=_
      simp [inj.eq_iff,Matrix.one_apply,eq_comm] 
    have normV (x : Vec k) : ∑ i, ((V*ᵥx) i)^2=∑ j, (x j)^2 := by
      have h : (V*ᵥx) ⬝ᵥ (V*ᵥx)=x ⬝ᵥ x := by
        rw [dotProduct_mulVec,←vecMul_transpose,Matrix.vecMul_vecMul,vtv,vecMul_one]
      simpa [dotProduct,pow_two] using h
    have hV : contraction V 1 := fun x => by simp [normV]
    refine ⟨U*Y*Vᵀ,V*ᵥd,contraction_mul (contraction_mul hU hY) (contraction_transpose hV),
      (normV d).le.trans hd,?_⟩
    have hz : ((TriangularLower.mask k).hadamard Y)*ᵥd=rowLengths c z := funext he
    have eq : (D.hadamard (U*Y*Vᵀ))*ᵥ(V*ᵥd)=z := by
      rw [reverse_mask c U V Y hU' vp,←Matrix.mulVec_mulVec,Matrix.mulVec_mulVec d Vᵀ V,
        vtv,one_mulVec,←Matrix.mulVec_mulVec,hz]
      exact funext (fun j => block_restore p z j (c.row j).isLt)
    exact congrFun eq

theorem rowLengths_smul (c : ChainCodes D k) (z : Vec s) {a : ℝ} (ha : 0≤a) :
    rowLengths c (a • z)=a • rowLengths c z := by
  funext t
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ha (Real.sqrt_nonneg _))).mp
  change radii _ _ t ^2=(a*radii _ _ t)^2
  rw [radii_sq,mul_pow,radii_sq,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : (c.row j).val=t.val <;> simp [h,mul_pow]

/-- The manuscript's gauges coincide exactly, also for the zero block vector. -/
theorem radial_gauge (c : ChainCodes D k) (z : Vec s) :
    gauge (schurBody D) z = gauge (schurBody (TriangularLower.mask k)) (rowLengths c z) := by
  rw [gauge_def,gauge_def]; congr 1; ext t
  simp only [mem_ofPred_eq,mem_Ioi]
  apply and_congr_right; intro ht
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne',mem_smul_set_iff_inv_smul_mem₀ ht.ne',
    radial_compression c,rowLengths_smul c z (inv_nonneg.mpr ht.le)]
end Paper.Threshold




