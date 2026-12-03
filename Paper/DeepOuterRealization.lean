import Paper.DeepOuterFactors
import Paper.DeepOuterEndpoints

/-! Realization of the explicit deep-tail model by its own covariance states. -/
noncomputable section
namespace Paper.DeepOuter
open ScalarPrice ExactLifts PaperGeometry JointOuter Set
open scoped RealInnerProductSpace
variable {n r s : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

private theorem head_coord (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n) (x : Space n) (i) :
    ((frameSplit hv idx x).fst) i=⟪v (idx (.inl i)),x⟫ := by
  have eq := (frameSplit hv idx).inner_map_map (v (idx (.inl i))) x
  rw [frameSplit_head] at eq
  change ⟪EuclideanSpace.basisFun (Fin r) ℝ i,(frameSplit hv idx x).fst⟫+
    ⟪(0:Space s),(frameSplit hv idx x).snd⟫=_ at eq
  simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using eq

theorem tail_coordinate (hv : Orthonormal ℝ v) (idx : Fin r ⊕ Fin s ≃ Fin n) (x : Space n) (i) :
    ((frameSplit hv idx x).snd) i=⟪v (idx (.inr i)),x⟫ := by
  have eq := (frameSplit hv idx).inner_map_map (v (idx (.inr i))) x
  rw [frameSplit_tail] at eq
  change ⟪(0:Space r),(frameSplit hv idx x).fst⟫+
    ⟪EuclideanSpace.basisFun (Fin s) ℝ i,(frameSplit hv idx x).snd⟫=_ at eq
  simpa [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left] using eq

private theorem in_plateau (hv : Orthonormal ℝ v) (k : Fin n) (δ : ℝ) {x : Space n}
    (hx : ∀ i, a i<a k-2*δ → ⟪v i,x⟫=0) : x∈plateau v a k δ := by
  have eq : ∑ i, ⟪v i,x⟫ • v i=x := by simpa using (frameBasis hv).sum_repr' x
  rw [←eq]; apply Submodule.sum_mem; intro i _
  by_cases h : a k-2*δ≤a i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,h,rfl⟩)
  · simp [hx i (lt_of_not_ge h)]

/-- For the retained versus discarded splitting, each exchange at the more
than twice-the-budget threshold is made with states in the original model. -/
theorem body_geometry (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0≤δ) (hm : 0<M) :
    let e := frameSplit hf.1 idx
    let h := fun i : Fin r => a (idx (.inl i))
    let l := fun j : Fin s => a (idx (.inr j))
    let C := body e h l (a k-2*δ) δ M
    let K := covarianceClass A k δ M
    K⊆C ∧ ∀ x∈C, (2*Real.sqrt 5)⁻¹ • x∈halfDiff K ∧ (3:ℝ)⁻¹ • x∈convexHull ℝ K := by
  dsimp only
  let e := frameSplit hf.1 idx
  let h := fun i : Fin r => a (idx (.inl i))
  let l := fun j : Fin s => a (idx (.inr j))
  let θ := a k-2*δ
  have high (i) : a k≤h i := hf.2.1 (hh i)
  have above (i) : θ≤h i := by dsimp [θ]; linarith [high i]
  have gap (j) (hj : l j<θ) (i) : l j<h i := hj.trans_le (above i)
  constructor
  · apply Set.Subset.trans _ (opBody_subset_body e h l θ hd hm.le gap)
    apply covariance_subset_opBody hA hf k _ _ _ (frameSplit_diagonal hf idx)
    intro i hi
    obtain ⟨j,rfl⟩ := idx.surjective i
    cases j with
    | inl j => rw [frameSplit_head]; rfl
    | inr j => exact ((ht j).not_ge hi).elim
  · intro x hx
    obtain ⟨hxM,hxt⟩ := hx
    obtain ⟨X,c,hc,hres,hX,_⟩ := realize_tail h l θ hd hm.le gap hxt
    let z := e.symm (WithLp.toLp 2 ((0:Space r),X c))
    let p := x-z
    let d := e.symm (WithLp.toLp 2 (c,(0:Space s)))
    have ez : e z=WithLp.toLp 2 ((0:Space r),X c) := e.apply_symm_apply _
    have ed : e d=WithLp.toLp 2 (c,(0:Space s)) := e.apply_symm_apply _
    have zcoord (i) : ⟪v i,z⟫=if a i<θ then ⟪v i,x⟫ else 0 := by
      obtain ⟨j,rfl⟩ := idx.surjective i
      cases j with
      | inl j =>
        rw [if_neg (not_lt.mpr (above j)),←head_coord hf.1 idx]
        change (e z).fst j=0; rw [ez]; rfl
      | inr j =>
        rw [←tail_coordinate hf.1 idx,←tail_coordinate hf.1 idx]
        change (e z).snd j=_
        rw [ez]
        exact congrFun hX j
    have hp : p∈plateau v a k δ := by
      apply in_plateau hf.1; intro i hi
      change ⟪v i,x-z⟫=0
      rw [inner_sub_right,zcoord,if_pos hi,sub_self]
    have dp : d∈plateau v a k δ := by
      apply in_plateau hf.1; intro i hi
      obtain ⟨j,rfl⟩ := idx.surjective i
      cases j with
      | inl j => exact ((above j).not_gt hi).elim
      | inr j =>
        rw [←tail_coordinate hf.1 idx]
        change (e d).snd j=0; rw [ed]; rfl
    have orth : z∈(plateau v a k δ)ᗮ := by
      apply (Submodule.mem_orthogonal' _ _).mpr
      have inc : plateau v a k δ≤LinearMap.ker (innerSL ℝ z).toLinearMap := by
        apply Submodule.span_le.mpr; rintro _ ⟨i,hi,rfl⟩
        change ⟪z,v i⟫=0
        rw [real_inner_comm,zcoord,if_neg (not_lt.mpr hi)]
      exact fun _ hy => inc hy
    have dc : ‖d‖≤M := by
      have eq : ‖d‖^2=‖c‖^2 := by rw [←e.norm_map d,ed,WithLp.prod_norm_sq_eq_of_L2]; simp
      exact (le_of_sq_le_sq eq.le (norm_nonneg c)).trans hc
    have eq : p+z=x := sub_add_cancel _ _
    have pz : ‖p‖^2+‖z‖^2≤M^2 := by
      have t := pow_le_pow_left₀ (norm_nonneg x) hxM 2
      rw [←eq,norm_add_sq_real,Submodule.inner_right_of_mem_orthogonal hp orth] at t; linarith
    rw [←eq]
    apply endpoint_sandwich (plateau v a k δ) hm (fun _ hq hM => plateau_ball_subset hA hf k hd hM hq)
      hp dp dc pz (Submodule.inner_right_of_mem_orthogonal dp orth)
    intro t u hs hn
    let Y := (u/2) • X
    have sy : ‖Y.comp (coordDiag h)-(coordDiag l).comp Y‖≤δ := by
      have he : Y.comp (coordDiag h)-(coordDiag l).comp Y=(u/2) • (X.comp (coordDiag h)-(coordDiag l).comp X) := by
        ext w; simp [Y,smul_sub]
      rw [he,norm_smul,Real.norm_eq_abs,abs_div,hs]; norm_num; linarith
    have hs2 : u*u=1 := by have u := sq_abs u; rw [hs] at u; nlinarith
    have point : e (t • ((2*u) • d+z)) = WithLp.toLp 2 ((t*(2*u)) • c,Y ((t*(2*u)) • c)) := by
      rw [map_smul,map_add,map_smul,ed,ez]
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · change t • ((2*u) • c+0)=(t*(2*u)) • c
        rw [add_zero,smul_smul]
      · change t • ((2*u) • (0:Space s)+X c)= (u/2) • X ((t*(2*u)) • c)
        rw [smul_zero,zero_add,map_smul,smul_smul]
        congr 1; nlinarith [congrArg (fun a : ℝ => t*a) hs2]
    rw [←e.symm_apply_apply (t • _),point]
    apply covariance_graph_ball hA k e _ _ (frameSplit_diagonal hf idx) (frameSplit_head_witness hA hf k idx high)
      Y sy _ _
    rwa [←point,e.norm_map]
end Paper.DeepOuter


