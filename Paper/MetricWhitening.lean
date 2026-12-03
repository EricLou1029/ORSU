import Paper.JointOuterCoordinates
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-! State and noise metrics, background subtraction, and row normalization in §13. -/
noncomputable section
namespace Paper.MetricWhitening
open Matrix ScalarPrice
open scoped MatrixOrder
variable {n m : ℕ}

private theorem root_facts {H : Matrix (Fin n) (Fin n) ℝ} (h : H.PosDef) :
    let B := CFC.sqrt H
    Bᵀ=B ∧ B⁻¹ᵀ=B⁻¹ ∧ B*B=H ∧ B⁻¹*B⁻¹=H⁻¹ ∧ B⁻¹*B=1 ∧ B*B⁻¹=1 := by
  intro B
  have herm : B.IsHermitian := (CFC.sqrt_nonneg H).posSemidef.isHermitian
  have q : B^2=H := CFC.sq_sqrt H h.posSemidef.nonneg
  have uq : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
    intro z
    have hd := congrArg Matrix.det q
    rw [pow_two,Matrix.det_mul,z,zero_mul] at hd
    exact h.det_pos.ne' hd.symm)
  refine ⟨(conjTranspose_eq_transpose_of_trivial B).symm.trans herm.eq,
    (conjTranspose_eq_transpose_of_trivial B⁻¹).symm.trans herm.inv.eq,by simpa [pow_two] using q,
    ?_, B.nonsing_inv_mul uq,B.mul_nonsing_inv uq⟩
  rw [←pow_two,inv_pow',q]

private theorem move_root {H : Matrix (Fin n) (Fin n) ℝ} (h : Hᵀ=H) (v w : Fin n → ℝ) :
    (H *ᵥ v) ⬝ᵥ w = v ⬝ᵥ H *ᵥ w := by
  rw [dotProduct_mulVec,←vecMul_transpose H v,h]

/-- Raw and whitened observations, target, state norm, noise norm, and the exact row test. -/
theorem metric_whitening (G : Matrix (Fin n) (Fin n) ℝ) (Snoise : Matrix (Fin m) (Fin m) ℝ)
    (hg : G.PosDef) (hs : Snoise.PosDef) (L : Matrix (Fin m) (Fin n) ℝ)
    (f f₀ w : Fin n → ℝ) (e : Fin m → ℝ) :
    let B := CFC.sqrt G
    let C := CFC.sqrt Snoise
    let x := B *ᵥ (f-f₀)
    let O := C⁻¹ * L * B⁻¹
    let l := B⁻¹ *ᵥ w
    C⁻¹ *ᵥ ((L *ᵥ f+e)-L *ᵥ f₀) = O *ᵥ x + C⁻¹ *ᵥ e ∧
    w ⬝ᵥ f=w ⬝ᵥ f₀+l ⬝ᵥ x ∧
    ‖WithLp.toLp 2 x‖=Real.sqrt ((f-f₀) ⬝ᵥ G *ᵥ (f-f₀)) ∧
    ‖WithLp.toLp 2 (C⁻¹ *ᵥ e)‖=Real.sqrt (e ⬝ᵥ Snoise⁻¹ *ᵥ e) ∧
    (O*Oᵀ=1 ↔ L*G⁻¹*Lᵀ=Snoise) := by
  intro B C x O l
  obtain ⟨b,bi,bb,bii,bib,_⟩ := root_facts hg
  obtain ⟨_,ci,cc,cii,cic,cci⟩ := root_facts hs
  change Bᵀ=B at b
  change B⁻¹ᵀ=B⁻¹ at bi
  change B*B=G at bb
  change B⁻¹*B⁻¹=G⁻¹ at bii
  change B⁻¹*B=1 at bib
  change C⁻¹ᵀ=C⁻¹ at ci
  change C*C=Snoise at cc
  change C⁻¹*C⁻¹=Snoise⁻¹ at cii
  change C⁻¹*C=1 at cic
  change C*C⁻¹=1 at cci
  have aux {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (dh : Dᵀ=D) :
      ‖WithLp.toLp 2 (D *ᵥ z)‖=Real.sqrt (z ⬝ᵥ (D*D) *ᵥ z) := by
    rw [←Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,←mulVec_mulVec,←move_root dh]
    congr 1
    simp [dotProduct,pow_two]
  refine ⟨?_,?_,bb ▸ aux B (f-f₀) b,cii ▸ aux C⁻¹ e ci,?_⟩
  · change C⁻¹ *ᵥ ((L *ᵥ f+e)-L *ᵥ f₀)=(C⁻¹*L*B⁻¹) *ᵥ B *ᵥ (f-f₀)+C⁻¹ *ᵥ e
    rw [mulVec_mulVec,Matrix.mul_assoc,bib,Matrix.mul_one,←mulVec_mulVec]
    simp only [Matrix.mulVec_sub,Matrix.mulVec_add]
    abel
  · change _ = _ + (B⁻¹ *ᵥ w) ⬝ᵥ B *ᵥ (f-f₀)
    rw [move_root bi,mulVec_mulVec,bib,one_mulVec,dotProduct_sub]; ring
  · change (C⁻¹*L*B⁻¹)*(C⁻¹*L*B⁻¹)ᵀ=1 ↔ _
    rw [transpose_mul,transpose_mul,bi,ci]
    have factor : C⁻¹*L*B⁻¹*(B⁻¹*(Lᵀ*C⁻¹))= C⁻¹*(L*G⁻¹*Lᵀ)*C⁻¹ := by
      rw [←bii]; simp only [Matrix.mul_assoc]
    rw [factor,←cc]
    constructor
    · intro eq
      have r := congrArg (fun D => C*D*C) eq
      change C*(C⁻¹*(L*G⁻¹*Lᵀ)*C⁻¹)*C=C*1*C at r
      rwa [←Matrix.mul_assoc,←Matrix.mul_assoc,cci,one_mul,Matrix.mul_assoc,cic,mul_one,mul_one] at r
    · intro eq
      rw [eq,←Matrix.mul_assoc,cic,one_mul,cci]
end Paper.MetricWhitening
