import Paper.Ellipsoid
import Paper.ReportingSelection

/-! The parameter-dependent ray formula for ellipsoidal risk in Appendix I. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Set VectorRisk
open scoped RealInnerProductSpace
variable {n m p : ℕ}

def rayCost (W : Endom n) (O : Space n →L[ℝ] Space m) (R ν : ℝ) (x : Space n) :=
  max (⟪x,W x⟫ / R^2) (‖O x‖^2 / ν^2)

private theorem ray_smul (W : Endom n) (O : Space n →L[ℝ] Space m) (R ν t : ℝ) (x : Space n) :
    rayCost W O R ν (t • x)= t^2*rayCost W O R ν x := by
  simp only [rayCost,map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_max_of_nonneg _ _ (sq_nonneg t)]
  congr 1 <;> ring

theorem ray_risk (W : Endom n) (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p)
    (hW : W.IsPositive) (definite : ∀ x : Space n, x≠0 → 0<⟪x,W x⟫)
    {R ν : ℝ} (hr : 0<R) (hn : 0<ν) (d : 0<n) :
    let K := {x : Space n | ⟪x,W x⟫≤R^2}
    IsGreatest ((fun u => ‖T u‖^2 / rayCost W O R ν u) '' Metric.sphere 0 1) (risk K O T ν ^ 2) := by
  intro K
  let c := rayCost W O R ν
  let value := risk K O T ν ^ 2
  have pos (x : Space n) (nz : x≠0) : 0<c x :=
    (div_pos (definite x nz) (sq_pos_of_pos hr)).trans_le (le_max_left ..)
  have feas (x : Space n) : c x≤1 ↔ x∈K ∧ ‖O x‖≤ν := by
    change max _ _ ≤ _ ↔ _; rw [max_le_iff,div_le_one (sq_pos_of_pos hr),div_le_one (sq_pos_of_pos hn)]
    exact and_congr_right (fun _ => sq_le_sq₀ (norm_nonneg _) hn.le)
  obtain ⟨⟨z,hz,score⟩,cap⟩ := (Ellipsoid.ellipsoid_risk_squared W O T hW definite hr hn.le).1
  change ‖T z‖^2=value at score
  have bound (u : Space n) (h : u∈Metric.sphere 0 1) : ‖T u‖^2/c u≤value := by
    have nz : u≠0 := by rintro rfl; simp at h
    have pp := pos u nz
    let t := (Real.sqrt (c u))⁻¹
    have scale : t^2=(c u)⁻¹ := by rw [show t=(Real.sqrt (c u))⁻¹ from rfl,inv_pow,Real.sq_sqrt pp.le]
    have good : c (t • u)≤1 := by change rayCost W O R ν _≤1; rw [ray_smul,scale,←show c u=rayCost W O R ν u from rfl,inv_mul_cancel₀ pp.ne']
    have b := cap (mem_image_of_mem (fun x => ‖T x‖^2) ((feas _).mp good))
    rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,scale] at b
    simpa [div_eq_mul_inv,mul_comm,value] using b
  refine ⟨?_,?_⟩
  · by_cases zz : z=0
    · let u := (EuclideanSpace.basisFun (Fin n) ℝ) ⟨0,d⟩
      have hu : u∈Metric.sphere 0 1 := by simp [u]
      have zero : value=0 := by simpa [zz,value] using score.symm
      refine ⟨u,hu,le_antisymm (bound u hu) ?_⟩
      change value≤_; rw [zero]; exact div_nonneg (sq_nonneg _) (le_max_of_le_right (by positivity))
    · let t := ‖z‖⁻¹
      have zp := norm_pos_iff.mpr zz
      have hu : t • z ∈ Metric.sphere 0 1 := by simp [t,norm_smul,inv_mul_cancel₀ zp.ne']
      refine ⟨_,hu,le_antisymm (bound _ hu) ?_⟩
      change value≤‖T (t • z)‖^2/rayCost W O R ν (t • z)
      rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ray_smul,mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero zp.ne'))]
      rw [←score]; apply (le_div_iff₀ (pos z zz)).mpr
      exact mul_le_of_le_one_right (sq_nonneg _) ((feas z).mpr hz)
  · rintro _ ⟨u,hu,rfl⟩; exact bound u hu

/-- Joint continuity in all the parameters on the positive-noise stratum. -/
theorem continuous_squared_risk {X : Type*} [TopologicalSpace X]
    (W : X → Endom n) (O : X → Space n →L[ℝ] Space m) (T : X → Space n →L[ℝ] Space p)
    (R ν : X → ℝ) (cw : Continuous W) (co : Continuous O) (ct : Continuous T)
    (cr : Continuous R) (cn : Continuous ν) (hw : ∀ x, (W x).IsPositive)
    (definite : ∀ x u, u≠0 → 0<⟪u,W x u⟫) (hr : ∀ x, 0<R x) (hn : ∀ x, 0<ν x)
    (d : 0<n) : Continuous fun x => risk {u | ⟪u,W x u⟫≤(R x)^2} (O x) (T x) (ν x)^2 := by
  let S := ↥(Metric.sphere (0 : Space n) 1)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let f (x : X) (u : S) := ‖T x u.val‖^2 / rayCost (W x) (O x) (R x) (ν x) u.val
  have hf : Continuous (fun z : X×S => f z.1 z.2) := by
    dsimp [f,rayCost,S]
    apply Continuous.div
    · fun_prop
    · apply Continuous.max
      · apply Continuous.div
        · fun_prop
        · fun_prop
        · intro z; exact pow_ne_zero _ (hr z.1).ne'
      · apply Continuous.div
        · fun_prop
        · fun_prop
        · intro z; exact pow_ne_zero _ (hn z.1).ne'
    · intro z
      have hz : (z.2 : Space n) ≠ 0 := by
        have mem := z.2.property; rintro h; simp [h] at mem
      exact ((div_pos (definite z.1 z.2 hz) (sq_pos_of_pos (hr _))).trans_le (le_max_left ..)).ne'
  apply (isCompact_univ (X := S)).continuous_sSup (f := f) hf |>.congr
  intro x
  have hsv := ray_risk (W x) (O x) (T x) (hw x) (definite x) (hr x) (hn x) d
  apply Eq.trans _ hsv.csSup_eq
  congr 1; ext v; constructor
  · rintro ⟨u,_,rfl⟩; exact ⟨u.val,u.property,rfl⟩
  · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,Set.mem_univ _,rfl⟩
end Paper.Reporting
