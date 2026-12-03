import Paper.TwoLevelStates
import Paper.SharpExtension

/-! Appendix C. Exact half-differences, hull, and every scalar experiment. -/
noncomputable section
namespace Paper.TwoLevel
open Set ScalarPrice Metric
open scoped RealInnerProductSpace
variable {n : ℕ}

def slab (V : Submodule ℝ (Space n)) (M d : ℝ) :=
  {x : Space n | ‖x‖≤M ∧ ‖Vᗮ.starProjection x‖≤M*d}

private theorem axis (V : Submodule ℝ (Space n)) (rank : 2≤Module.finrank ℝ V) (x : Space n) :
    ∃ u∈V, ‖u‖=1 ∧ ⟪x,u⟫=0 := by
  let f := (innerSL ℝ x).toLinearMap.comp V.subtype
  have small : Module.finrank ℝ ℝ < Module.finrank ℝ V := by rw [Module.finrank_self]; omega
  obtain ⟨u,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=f) small)
  have np : 0<‖(u:Space n)‖ := norm_pos_iff.mpr (fun h => hn (Subtype.ext h))
  refine ⟨‖(u:Space n)‖⁻¹ • (u:Space n),V.smul_mem _ u.property,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np),inv_mul_cancel₀ np.ne']
  · rw [real_inner_smul_right,show ⟪x,(u:Space n)⟫=0 from hz,mul_zero]

theorem halfDiff_hull (V : Submodule ℝ (Space (n+1))) {a b δ M : ℝ}
    (hb : 0≤b) (hδ : 0≤δ) (hg : 2*δ<a-b) (hM : 0≤M) (k : Fin (n+1))
    (rank : k.val<Module.finrank ℝ V) (two : 2≤Module.finrank ℝ V) :
    let K := covarianceClass (nominal V a b) k δ M
    halfDiff K=slab V M (sine δ (a-b)) ∧ convexHull ℝ K=slab V M (sine δ (a-b)) := by
  dsimp only
  let K := covarianceClass (nominal V a b) k δ M
  let d := sine δ (a-b)
  have eq := compatible_states V hb hδ hg k rank (M:=M)
  have d0 : 0≤d := (half_angle hδ hg).1
  have inc : K ⊆ slab V M d := by
    intro x hx; change x∈covarianceClass _ _ _ _ at hx; rw [eq] at hx
    exact ⟨hx.1,hx.2.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.1 d0)⟩
  have cv : Convex ℝ (slab V M d) := by
    have seteq : slab V M d=closedBall 0 M ∩ Vᗮ.starProjection ⁻¹' closedBall 0 (M*d) := by
      ext x; simp [slab,mem_closedBall]
    rw [seteq]
    exact (convex_closedBall _ _).inter ((convex_closedBall _ _).linear_preimage Vᗮ.starProjection.toLinearMap)
  have upper := convexHull_min inc cv
  have mid : halfDiff K ⊆ convexHull ℝ K := halfDiff_subset_hull (fun _ h => covarianceClass_neg h)
  have low : slab V M d ⊆ halfDiff K := by
    rintro x ⟨hn,hq⟩
    obtain ⟨u,hu,un,orth⟩ := axis V two x
    let t := Real.sqrt (M^2-‖x‖^2)
    have t2 : t^2=M^2-‖x‖^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hn 2))
    have zero : Vᗮ.starProjection u=0 := by rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr hu,sub_self]
    have endpoint (s : ℝ) (root : s^2=t^2) : x+s • u∈K := by
      have lens : ‖x+s • u‖=M := by
        have v := norm_add_sq_real x (s • u)
        rw [real_inner_smul_right,orth,norm_smul,Real.norm_eq_abs,un,mul_one,sq_abs] at v
        exact (sq_eq_sq₀ (norm_nonneg _) hM).mp (by linarith)
      change x+s • u∈covarianceClass _ _ _ _
      rw [eq]; refine ⟨lens.le,?_⟩
      rw [map_add,map_smul,zero,smul_zero,add_zero,lens,mul_comm]; exact hq
    refine ⟨x+t • u,endpoint t rfl,-(x+(-t) • u),covarianceClass_neg (endpoint _ (by ring)),?_⟩
    module
  exact ⟨Subset.antisymm (mid.trans upper) low,Subset.antisymm upper (low.trans mid)⟩

theorem scalar_benchmark (V : Submodule ℝ (Space (n+1))) {a b δ M ε : ℝ}
    (hb : 0≤b) (hδ : 0≤δ) (hg : 2*δ<a-b) (hM : 0≤M) (hε : 0≤ε)
    (k : Fin (n+1)) (rank : k.val<Module.finrank ℝ V) (two : 2≤Module.finrank ℝ V)
    {m : ℕ} (O : Space (n+1) →L[ℝ] Space m) (T : Space (n+1) →L[ℝ] ℝ) :
    let K := covarianceClass (nominal V a b) k δ M
    ScalarPrice.risk K O T ε=ScalarPrice.linearRisk K O T ε ∧
      IsGreatest ((fun x => |T x|) '' {x | ‖x‖≤M ∧ ‖Vᗮ.starProjection x‖≤M*sine δ (a-b) ∧ ‖O x‖≤ε})
        (ScalarPrice.risk K O T ε) := by
  dsimp only
  let K := covarianceClass (nominal V a b) k δ M
  have hn : K.Nonempty := ⟨0,zero_mem_covarianceClass (nominal_pos V (by linarith) hb) hδ hM⟩
  have hc : IsCompact K := covarianceClass_compact
  have sy (x) (hx : x∈K) := covarianceClass_neg hx
  obtain ⟨hd,hh⟩ := halfDiff_hull V hb hδ hg hM k rank two
  have eq : ScalarPrice.risk K O T ε=ScalarPrice.linearRisk K O T ε := by
    rw [risk_eq_ambiguity hc hn hε,linearRisk_eq_ambiguity hc hn sy hε,hd,hh]
  refine ⟨eq,?_⟩
  have max := (Paper.VectorRisk.scalarRisk_hull_max hc hn sy O T hε).1
  rw [hh,←eq] at max
  convert max using 1
  ext y; simp only [mem_image,mem_ofPred_eq,slab,and_assoc]

end Paper.TwoLevel
