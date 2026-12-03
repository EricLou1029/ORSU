import Paper.TraceEquality
import Paper.Plateau

/-! Section 2. The projection-trace definition with the full cutoff eigenspace. -/
noncomputable section
namespace Paper.TraceCutoff
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

def above (v : Fin n → Space n) (a : Fin n → ℝ) (level : ℝ) :=
  Submodule.span ℝ (v '' {i | level<a i})
def atLeast (v : Fin n → Space n) (a : Fin n → ℝ) (level : ℝ) :=
  Submodule.span ℝ (v '' {i | level≤a i})

theorem atLeast_mem_iff (on : Orthonormal ℝ v) (level : ℝ) (x : Space n) :
    x∈atLeast v a level ↔ ∀ i,a i<level → ⟪v i,x⟫=0 := by
  constructor
  · intro hx i hi
    have sub : atLeast v a level≤LinearMap.ker (innerSL ℝ (v i)).toLinearMap := by
      apply Submodule.span_le.mpr; rintro _ ⟨j,hj,rfl⟩
      change ⟪v i,v j⟫=0
      rw [orthonormal_iff_ite.mp on,if_neg (by intro eq; subst j; exact hi.not_ge hj)]
    exact sub hx
  · intro hx
    have exp : ∑ i,⟪v i,x⟫ • v i=x := by simpa using (frameBasis on).sum_repr' x
    rw [←exp]; apply Submodule.sum_mem; intro i _
    by_cases h : level≤a i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,h,rfl⟩)
    · simp [hx i (lt_of_not_ge h)]

theorem trace_projection (S : Submodule ℝ (Space n)) :
    LinearMap.trace ℝ (Space n) S.starProjection.toLinearMap=(Module.finrank ℝ S:ℝ) := by
  have eq : S.starProjection.toLinearMap=S.subtype.comp S.orthogonalProjectionOnto.toLinearMap := rfl
  rw [eq,LinearMap.trace_comp_comm']
  have id : S.orthogonalProjectionOnto.toLinearMap.comp S.subtype=LinearMap.id := by
    apply LinearMap.ext; intro x; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  rw [id,LinearMap.trace_id]

theorem trace_weighted (hf : OrderedFrame A v a) (S : Submodule ℝ (Space n)) :
    LinearMap.trace ℝ (Space n) (S.starProjection.comp A).toLinearMap =
      ∑ i,a i*‖S.starProjection (v i)‖^2 := by
  rw [LinearMap.trace_eq_sum_inner _ (frameBasis hf.1)]
  apply Finset.sum_congr rfl; intro i _
  change ⟪frameBasis hf.1 i,S.starProjection (A (frameBasis hf.1 i))⟫=_
  rw [frameBasis_apply,hf.2.2,map_smul,real_inner_smul_right,real_inner_comm]
  exact congrArg (fun r => a i*r) (S.re_inner_starProjection_eq_normSq _)

theorem trace_characterization (hf : OrderedFrame A v a) (k : Fin n) (S : Submodule ℝ (Space n))
    (rank : Module.finrank ℝ S=k.val+1) :
    LinearMap.trace ℝ (Space n) (S.starProjection.comp A).toLinearMap≤∑ i∈Finset.Iic k,a i ∧
    (LinearMap.trace ℝ (Space n) (S.starProjection.comp A).toLinearMap=∑ i∈Finset.Iic k,a i ↔
      above v a (a k)≤S ∧ S≤atLeast v a (a k)) := by
  let t (i : Fin n) := ‖S.starProjection (v i)‖^2
  have unit (i : Fin n) : t i∈Icc 0 1 := by
    refine ⟨sq_nonneg _,?_⟩
    have h := (S.norm_starProjection_apply_le (v i)).trans_eq (hf.1.norm_eq_one i)
    simpa only [t,one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have mass : (∑ i,t i)=(k.val+1:ℕ) := by
    have h := trace_projection S
    rw [LinearMap.trace_eq_sum_inner _ (frameBasis hf.1),rank] at h
    apply Eq.trans _ h
    apply Finset.sum_congr rfl; intro i _
    change ‖S.starProjection (v i)‖^2=⟪frameBasis hf.1 i,S.starProjection (frameBasis hf.1 i)⟫
    rw [frameBasis_apply,real_inner_comm]; exact (S.re_inner_starProjection_eq_normSq _).symm
  have full (i : Fin n) : t i=1 ↔ v i∈S := by
    rw [S.mem_iff_norm_starProjection,hf.1.norm_eq_one]
    change ‖S.starProjection (v i)‖^2=1 ↔ _
    rw [←sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow]
  have zero (i : Fin n) : t i=0 ↔ v i∈Sᗮ := by
    change ‖S.orthogonalProjectionOnto (v i)‖^2=0 ↔ _
    rw [sq_eq_zero_iff,norm_eq_zero,S.orthogonalProjectionOnto_eq_zero_iff]
  rw [trace_weighted hf]
  obtain ⟨bound,eq⟩ := equality_case k a t hf.2.1 unit mass
  refine ⟨bound,eq.trans ?_⟩
  constructor
  · rintro ⟨top,bot⟩; refine ⟨Submodule.span_le.mpr ?_,?_⟩
    · rintro _ ⟨i,hi,rfl⟩; exact (full i).mp (top i hi)
    · intro x hx; apply (atLeast_mem_iff hf.1 _ _).mpr; intro i hi
      rw [real_inner_comm]; exact (S.mem_orthogonal _).mp ((zero i).mp (bot i hi)) x hx
  · rintro ⟨top,bot⟩; constructor
    · intro i hi; exact (full i).mpr (top (Submodule.subset_span ⟨i,hi,rfl⟩))
    · intro i hi; apply (zero i).mpr; apply (S.mem_orthogonal _).mpr
      intro x hx; rw [real_inner_comm]; exact (atLeast_mem_iff hf.1 _ _).mp (bot hx) i hi
end Paper.TraceCutoff
