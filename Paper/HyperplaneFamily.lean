import Paper.StrictEnergy
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The subspace-family formulation of Theorem 6.5. -/
noncomputable section
namespace Paper.HyperplaneEnergy
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimension, quotient dimension one is equivalent to being the
orthogonal hyperplane of a unit vector. -/
theorem codim_one_iff_unit_normal (W : Submodule ℝ E) :
    Module.finrank ℝ (E ⧸ W) = 1 ↔
      ∃ u : E, ‖u‖=1 ∧ ∀ x : E, x∈W ↔ ⟪x,u⟫=0 := by
  have hdim := W.finrank_add_finrank_orthogonal
  have hquot := W.finrank_quotient_add_finrank
  constructor
  · intro h
    have hperp : Module.finrank ℝ Wᗮ = 1 := by omega
    obtain ⟨n,hn,hspan⟩ := finrank_eq_one_iff'.mp hperp
    have hp : 0<‖(n:E)‖ := norm_pos_iff.mpr (fun e => hn (Subtype.ext e))
    let u : E := ‖(n:E)‖⁻¹ • (n:E)
    refine ⟨u,by simp [u,norm_smul,hp.ne'],fun x => ⟨?_,?_⟩⟩
    · intro hx
      simp [u,real_inner_smul_right,n.property x hx]
    · intro hx
      have xn : ⟪x,(n:E)⟫=0 := by simpa [u,real_inner_smul_right,hp.ne'] using hx
      rw [←W.orthogonal_orthogonal]
      apply (W.orthogonal.mem_orthogonal' x).mpr
      intro y hy
      obtain ⟨r,he⟩ := hspan ⟨y,hy⟩
      have eq : r • (n:E) = y := congrArg Subtype.val he
      rw [←eq,real_inner_smul_right,xn,mul_zero]
  · rintro ⟨u,hu,hm⟩
    have eq : W = (Submodule.span ℝ ({u} : Set E)).orthogonal := by
      ext x
      exact (hm x).trans Submodule.mem_orthogonal_singleton_iff_inner_left.symm
    have un : u ≠ 0 := by intro e; simp [e] at hu
    have eqperp : W.orthogonal = Submodule.span ℝ ({u} : Set E) := by
      rw [eq,Submodule.orthogonal_orthogonal]
    have hperp : Module.finrank ℝ W.orthogonal = 1 := by rw [eqperp,finrank_span_singleton un]
    omega

/-- Union of the closed unit balls of all subspaces in the given family. -/
def familyBalls (F : Set (Submodule ℝ E)) : Set E :=
  {x | ∃ W ∈ F, x ∈ W ∧ ‖x‖≤1}

/-- The manuscript's arbitrary, possibly infinite family of hyperplanes.
The two original members selected by the theorem are allowed to coincide. -/
theorem hyperplane_family_strict_energy {F : Set (Submodule ℝ E)} (hne : F.Nonempty)
    (hcodim : ∀ W ∈ F, Module.finrank ℝ (E ⧸ W)=1)
    {v : E} (hv : v ∈ convexHull ℝ (familyBalls F)) :
    ∃ W ∈ F, ∃ V ∈ F, ∃ x ∈ W, ∃ y ∈ V, v=x+y ∧ ‖x‖^2+‖y‖^2<1 := by
  classical
  let N := {u : E | ‖u‖=1 ∧ ∃ W ∈ F, ∀ x : E, x∈W ↔ ⟪x,u⟫=0}
  have hN : N.Nonempty := by
    obtain ⟨W,hW⟩ := hne
    obtain ⟨u,hu,hi⟩ := (codim_one_iff_unit_normal W).mp (hcodim W hW)
    exact ⟨u,hu,W,hW,hi⟩
  have eq : familyBalls F = slices N := by
    ext x
    constructor
    · rintro ⟨W,hW,hx,hn⟩
      obtain ⟨u,hu,hi⟩ := (codim_one_iff_unit_normal W).mp (hcodim W hW)
      exact ⟨hn,u,⟨hu,W,hW,hi⟩,(hi x).mp hx⟩
    · rintro ⟨hn,u,⟨_,W,hW,hi⟩,hx⟩
      exact ⟨W,hW,(hi x).mpr hx,hn⟩
  obtain ⟨u,⟨_,W,hW,hWu⟩,w,⟨_,V,hV,hVw⟩,x,y,hx,hy,hs,hen⟩ :=
    strict_energy hN (fun _ hu => hu.1) (eq ▸ hv)
  exact ⟨W,hW,V,hV,x,(hWu x).mpr hx,y,(hVw y).mpr hy,hs,hen⟩

end Paper.HyperplaneEnergy
