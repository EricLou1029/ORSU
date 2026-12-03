import Paper.CauchyMoment
import Paper.TriangleSubsets

/-! Exact row selection and the three-unit support error for Cauchy symbols. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice ExactLifts Threshold SpectralRecovery Sylvester Lorentz Matrix JointOuter
open scoped RealInnerProductSpace
variable {s r k n D : ℕ}

theorem harmonic_dyadic (m : ℕ) : harmonicSum (2^m) ≤ 1+(m:ℝ) := by
  induction m with
  | zero => norm_num [harmonicSum]
  | succ m ih =>
    let N := 2^m
    have pos : 0<(N:ℝ) := by dsimp [N]; positivity
    have h : (∑ j∈Finset.range N, 1/(((N+j:ℕ):ℝ)+1))≤1 := by
      calc _ ≤ ∑ _j∈Finset.range N, (N:ℝ)⁻¹ := by
              apply Finset.sum_le_sum; intro j _
              rw [←one_div]; apply one_div_le_one_div_of_le pos; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
           _ = _ := by simp [pos.ne']
    rw [pow_succ,Nat.mul_two,harmonicSum,Finset.sum_range_add,←harmonicSum]
    change harmonicSum N + _ ≤ _
    dsimp only [N] at h ⊢; push_cast at h ⊢; linarith

theorem enough_levels (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (D : ℕ)
    (large : (D:ℝ)+6≤‖schurMultiplier (Threshold.cauchy g a)‖) : 2^D-1≤rowCount (threshold g a) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,upper,_⟩ := threshold_structure g a hg ha j₀ i₀ hz
  by_contra! bad
  have le : rowCount (threshold g a)≤2^D := by omega
  have b := ((beta_le_h _).trans (harmonic_mono le)).trans (harmonic_dyadic D)
  linarith

def rowMap (R : Fin n ↪ Fin s) : Space s →L[ℝ] Space n := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 (fun i => x (R i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem rowMap_contract (R : Fin n ↪ Fin s) (x : Space s) : ‖rowMap R x‖≤‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (x (R i))^2) ≤ ∑ j, (x j)^2
  rw [←Finset.sum_map (f:=fun j => (x j)^2) Finset.univ R]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem selected_projection {A : Mat s r} (c : ChainCodes A k) (h : n≤k) :
    ∃ R : Fin n ↪ Fin s, rowMap R '' schurPrior A = schurPrior (TriangularLower.mask n) := by
  classical
  let e := Fin.castLEEmb h
  choose pick hp using c.rows
  have inj : Function.Injective pick := fun i j eq => (hp i).symm.trans ((congrArg c.row eq).trans (hp j))
  let R : Fin n ↪ Fin s := e.trans ⟨pick,inj⟩
  have hr (i : Fin n) : c.row (R i)=e i := hp _
  let c' : ChainCodes (A.submatrix R id) n := ⟨id,c.col,Function.surjective_id,fun t => c.cols (e t),
    fun t i => by change A (R t) i=_; rw [c.pattern,hr]; rfl⟩
  have mem (x : Vec n) : x∈schurBody (A.submatrix R id) ↔ x∈schurBody (TriangularLower.mask n) := by
    have rad : rowLengths c' x=fun i => |x i| := by
      funext t; change Real.sqrt (∑ i, if i.val=t.val then (x i)^2 else 0)=_
      simp [Fin.val_inj,Real.sqrt_sq_eq_abs]
    rw [radial_compression c',rad,schurBody_eq_factors]
    exact ⟨fun hx => factors_solid _ _ _ hx (by simp),fun hx => factors_solid _ _ _ hx (by simp)⟩
  refine ⟨R,?_⟩
  ext x; constructor
  · rintro ⟨z,hz,rfl⟩
    exact (mem _).mp (restrict_body A R hz)
  · intro hx
    refine ⟨WithLp.toLp 2 (pad R x.ofLp),(row_restrict_iff A R x.ofLp).mp ((mem _).mpr hx),?_⟩
    ext i; exact pad_in R _ i

theorem close_bodies {B A : Mat s r} (dist : ‖schurMultiplier B-schurMultiplier A‖≤3)
    {z : Space s} (hz : z∈schurPrior B) :
    ∃ y∈schurPrior A, ‖z-y‖≤3 := by
  obtain ⟨Y,c,hY,hc,eq⟩ := hz
  let y := action (A.hadamard Y) c
  refine ⟨y,⟨Y,c,hY,hc,rfl⟩,?_⟩
  let M := schurMultiplier B-schurMultiplier A
  have e : z-y=M (action Y) c := by
    have zz : action (B.hadamard Y) c=z := WithLp.ofLp_injective _ eq
    simp [M,y,zz]
  change ‖action Y‖≤1 at hY
  change ‖M‖≤3 at dist
  have op : ‖M (action Y)‖≤3 := (M.le_opNorm _).trans (by simpa using mul_le_mul dist hY (norm_nonneg _) (by norm_num))
  rw [e]
  exact ((M (action Y)).le_opNorm _).trans (by simpa using mul_le_mul op hc (norm_nonneg _) (by norm_num))
end Paper.CubeRecovery
