import Paper.CauchyRowSelection
import Paper.CubeRisk
import Mathlib.Analysis.LocallyConvex.Separation

/-! Quantitative transfer of the dyadic midpoint projection from the triangular
body to the positive Cauchy body, using the common Schur factors. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice ExactLifts Threshold SpectralRecovery Real
open scoped RealInnerProductSpace Pointwise
variable {s r k n d : ℕ}

theorem cube_of_support {C : Set (Space d)} (cc : IsCompact C) (cv : Convex ℝ C) {c a : ℝ}
    (inner : ∀ b : Space d, ∃ z∈C, c*(∑ i, |b i|) ≤ ⟪b,z⟫)
    (outer : ∀ (b : Space d), ∀ z∈C, ⟪b,z⟫ ≤ a*(∑ i, |b i|)) :
    cube d c⊆C ∧ C⊆cube d a := by
  constructor
  · intro x hx
    by_contra no
    obtain ⟨f,t,fl,lt⟩ := geometric_hahn_banach_closed_point cv cc.isClosed no
    let b := (InnerProductSpace.toDual ℝ (Space d)).symm f
    have he (x) : ⟪b,x⟫=f x := InnerProductSpace.toDual_symm_apply
    have bound : ⟪b,x⟫ ≤ c*(∑ i, |b i|) := by
      rw [show ⟪b,x⟫=∑ i,b i*x i by simp [PiLp.inner_apply,mul_comm],Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      calc _ ≤ |b i*x i| := le_abs_self _
           _ ≤ c*|b i| := by rw [abs_mul,mul_comm c]; exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    obtain ⟨z,hz,high⟩ := inner b
    rw [he] at bound high
    linarith [fl z hz]
  · intro x hx i
    let b := EuclideanSpace.single i (1:ℝ)
    have val : ⟪b,x⟫=x i := by simp [b,EuclideanSpace.inner_single_left]
    have mass : (∑ j, |b j|)=1 := by simp [b,PiLp.single_apply,apply_ite abs]
    have hp := outer b x hx
    have hn := outer (-b) x hx
    rw [mass,mul_one,val] at hp
    simp only [inner_neg_left,val,PiLp.neg_apply,abs_neg,mass,mul_one] at hn
    exact abs_le.mpr ⟨by linarith,hp⟩

def midpointBounds (P : Space n →L[ℝ] Space d) : Prop :=
  ‖P‖≤1/256 ∧
    (∀ b : Space d, ∃ z : Space n, z.ofLp∈schurBody (TriangularLower.mask n) ∧
      (∑ j, |b j|)/16≤⟪b,P z⟫) ∧
    (∀ (b : Space d) (z : Space n), z.ofLp∈schurBody (TriangularLower.mask n) → ⟪b,P z⟫≤∑ j, |b j|) ∧
    (∀ b : Space d, ‖P.adjoint b‖≤(∑ j, |b j|)/256)

theorem cauchy_cube_projection_of_midpoints (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (i₀ : Fin r) (hz : a i₀=0) (enough : n≤rowCount (threshold g a))
    (P : Space n →L[ℝ] Space d) (mid : midpointBounds P) :
    ∃ Q : Space s →L[ℝ] Space d, ‖Q‖≤1/256 ∧
      cube d (13/256) ⊆ Q '' schurPrior (Threshold.cauchy g a) ∧
      Q '' schurPrior (Threshold.cauchy g a) ⊆ cube d (259/256) := by
  let B := Threshold.cauchy g a
  let A := threshold g a
  obtain ⟨c⟩ := threshold_codes g a hz
  obtain ⟨R,sel⟩ := selected_projection c enough
  let Q := P.comp (rowMap R)
  obtain ⟨normP,lower,upper,adj⟩ := mid
  have normR : ‖rowMap R‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => by simpa using rowMap_contract R x)
  refine ⟨Q,(P.opNorm_comp_le _).trans (by simpa using mul_le_mul normP normR (norm_nonneg _) (by norm_num)),?_⟩
  obtain ⟨hc,cv,_⟩ := schurPrior_geometry B i₀ (fun j => by simp [B,Threshold.cauchy,hz,(hg j).ne'])

  have clos : ‖schurMultiplier B-schurMultiplier A‖≤3 := schur_distance g a hg ha
  have err (b : Space d) (x y : Space s) (hxy : ‖x-y‖≤3) :
      ⟪b,Q x⟫-⟪b,Q y⟫≤3*((∑ j, |b j|)/256) := by
    rw [←inner_sub_right,←map_sub]
    change ⟪b,P (rowMap R (x-y))⟫≤_
    rw [←P.adjoint_inner_left]
    have re := (rowMap_contract R (x-y)).trans hxy
    exact (real_inner_le_norm ..).trans (by rw [mul_comm 3]; exact mul_le_mul (adj b) re (norm_nonneg _) (by positivity))
  apply cube_of_support (hc.image Q.continuous) (cv.linear_image Q.toLinearMap)
  · intro b
    obtain ⟨z,hz,lb⟩ := lower b
    obtain ⟨x,hx,hv⟩ := (sel.symm ▸ hz : z∈rowMap R '' schurPrior A)
    obtain ⟨y,hy,near⟩ := close_bodies (show ‖schurMultiplier A-schurMultiplier B‖≤3 from (_root_.norm_sub_rev (schurMultiplier A) (schurMultiplier B)).le.trans clos) hx
    refine ⟨Q y,mem_image_of_mem _ hy,?_⟩
    rw [←hv] at lb; change _≤⟪b,Q x⟫ at lb
    linarith [err b x y near]
  · intro b z hz
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨y,hy,near⟩ := close_bodies clos hx
    have hit : rowMap R y ∈ schurPrior (TriangularLower.mask n) := sel ▸ mem_image_of_mem (rowMap R) hy
    have ub := upper b (rowMap R y) hit
    change ⟪b,Q y⟫≤_ at ub
    linarith [err b x y near]
end Paper.CubeRecovery
