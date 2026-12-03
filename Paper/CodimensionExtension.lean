import Paper.CodimensionAuerbach
import Paper.CodimensionConstants
import Paper.CodimensionCorrection
import Paper.CodimensionMoment
import Paper.CodimensionNorm
import Paper.CodimensionTarget

/-! The finite-codimension extension estimate on a solid, quadratically convex unit ball. -/
noncomputable section
namespace Paper.Codimension
open Set ScalarPrice Target Moment MeasureTheory ProbabilityTheory
open scoped Pointwise
variable {n m p : ℕ}

theorem extension_on_body (N : Space m →ₗᵢ[ℝ] Space n) (F : Space m →L[ℝ] Space p)
    {C : Set (Space n)} (hC : IsCompact C) (hc : Convex ℝ C) (hs : ∀ x ∈ C, -x ∈ C)
    (hn : (interior C).Nonempty) (solid : ∀ x ∈ C, ∀ y : Space n, (∀ i, |y i| ≤ |x i|) → y ∈ C)
    (hv : Convex ℝ (coordinateSquares C)) {L : ℝ} (hL : 0 ≤ L) (hf : ∀ u, N u ∈ C → ‖F u‖ ≤ L) :
    ∃ A : Space n →L[ℝ] Space p, (∀ u, A (N u)=F u) ∧
      ∀ x ∈ C, ‖A x‖ ≤ min (Real.sqrt p) (4*Real.sqrt (1+Real.log ((n-m:ℕ)+1:ℝ)))*L := by
  obtain ⟨V,A,w,hp,hV,fixed,hw,en,cost⟩ := extension_certificate N F hC hc hs hn solid hv
  let β := Real.sqrt (gramTrace F V)
  have bpos : 0 ≤ β := Real.sqrt_nonneg _
  have bs : β^2=gramTrace F V := Real.sq_sqrt (gramTrace_nonneg F hp)
  have allB (x : Space n) (hx : x ∈ C) : ‖A x‖ ≤ β :=
    (sq_le_sq₀ (norm_nonneg _) bpos).mp ((en x).trans ((cost _ hx).trans_eq bs.symm))
  have allL (x : Space n) (hx : x ∈ C) (hr : x ∈ N.toLinearMap.range) : ‖A x‖ ≤ L := by
    obtain ⟨u,rfl⟩ := hr
    change ‖A (N u)‖ ≤ L
    rw [fixed]; exact hf _ hx
  let E := N.toLinearMap.range
  let Q := Eᗮ.orthogonalProjectionOnto
  let d := Module.finrank ℝ Eᗮ
  have kd : d = n-m := by
    have hd := E.finrank_add_finrank_orthogonal
    have he : Module.finrank ℝ E=m := by
      rw [show E=N.toLinearMap.range from rfl,LinearMap.finrank_range_of_inj N.injective,finrank_euclideanSpace_fin]
    rw [he,finrank_euclideanSpace_fin] at hd
    change m+d=n at hd; omega
  have ker : Q.toLinearMap.ker=E := by simp [Q,Submodule.ker_orthogonalProjectionOnto]
  have surj : Function.Surjective Q := fun y => ⟨y.val,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  obtain ⟨z,φ,hz,hφ,hq⟩ := quotient_coordinates Q surj hC (prior_nhds hc hs hn)
  let μ := momentGaussian V hp
  let σ : Space n := WithLp.toLp 2 (fun i => Real.sqrt (squareMoment N.toContinuousLinearMap V i))
  have hσ (i) : 0 ≤ σ i := Real.sqrt_nonneg _
  have smem : σ ∈ C := ((coordinateSquares_sqrt solid _).mp hV).2
  let t := threshold d
  let ζ := tailScale d
  have ht : 0 < t := threshold_pos _
  have hζ : 0 ≤ ζ := (tailScale_pos _).le
  let a := fun u : Space m => WithLp.toLp 2 (fun i => clip (t*σ i) ((N u) i))
  let R := fun u : Space m => N u-a u
  let f := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).comp N.toContinuousLinearMap
  have var (i) : (∫ x,(f i x)^2 ∂μ)=(σ i)^2 := (momentGaussian_coordinate V hp N.toContinuousLinearMap i).trans
    (Real.sq_sqrt (squareMoment_nonneg _ hp i)).symm
  have hR (i) : MemLp (fun u => (R u) i) 2 μ := residual_memLp (f i) μ (mul_nonneg ht.le (hσ i))
  have mom (i) : (∫ u,((R u) i)^2 ∂μ) ≤ ζ^2*(σ i)^2 := by
    have z := gaussian_residual (f i) V hp ht.le (hσ i) (var i)
    rwa [show Real.exp (-t^2/2)=ζ^2 from gaussian_tail_scale d] at z
  have light (i) : lpNorm (fun x => (R x) i) 2 μ ≤ ζ*σ i := by
    rw [lpNorm_two (hR i).aestronglyMeasurable]
    apply Real.sqrt_le_iff.mpr ⟨mul_nonneg hζ (hσ i),?_⟩
    simpa [Real.norm_eq_abs,mul_pow] using mom i
  have cor (i) := functional_residual hR hζ hσ light smem solid (φ i) (fun x hx => hφ x hx i)
  have wr := weighted_residual hR A w hw en bpos hζ ((cost σ smem).trans_eq bs.symm) mom
  have disp (u) : ‖F u‖ ≤ L*t+(L+β)*(∑ i, |φ i (R u)|)+‖A (R u)‖ := by
    rw [←fixed]
    exact corrected_clipping N Q ker hc hC.isClosed (prior_nhds hc hs hn) hs solid z φ hz hq A allB allL
      ht hσ smem u (a u) (fun i => abs_clip_le (mul_nonneg ht.le (hσ i)) _)
  have bounds := correction_lpNorm (μ := μ) F (fun i x => φ i (R x)) (fun x => A (R x)) (add_nonneg hL bpos)
    (mul_nonneg hL ht.le) (fun i => (φ i).comp_memLp' (coordinate_memLp hR)) (A.comp_memLp' (coordinate_memLp hR)) disp cor
  have obj : lpNorm F 2 μ = β := by rw [lpNorm_two F.continuous.aestronglyMeasurable,momentGaussian_energy]
  rw [obj] at bounds
  have cb := codimension_bound d bpos hL (bounds.trans (add_le_add le_rfl wr))
  have dimb := moment_target_bound N F solid hL hf V hp hV
  refine ⟨A,fixed,fun x hx => (allB x hx).trans ?_⟩
  rw [min_mul_of_nonneg _ _ hL]
  exact le_min dimb (kd ▸ cb)
end Paper.Codimension
