import ScalarPrice.Geometry

/-! The two geometric certificates for the deep-tail body of Section 7. -/
noncomputable section
namespace Paper.DeepOuter
open Set ScalarPrice
open scoped RealInnerProductSpace Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A plateau ball together with the opposite graph lines through two
tail endpoints realizes the two dilations in the theorem. -/
theorem endpoint_sandwich {K : Set E} (P : Submodule ℝ E) {M : ℝ} (hm : 0<M)
    (ball : ∀ q∈P, ‖q‖≤M → q∈K) {p z d : E} (hp : p∈P) (hd : d∈P)
    (hdM : ‖d‖≤M) (hpd : ‖p‖^2+‖z‖^2≤M^2) (hz : ⟪d,z⟫=0)
    (graph : ∀ (t s : ℝ), |s|=1 → ‖t • ((2*s) • d+z)‖≤M → t • ((2*s) • d+z)∈K) :
    (2*Real.sqrt 5)⁻¹ • (p+z) ∈ halfDiff K ∧ (3:ℝ)⁻¹ • (p+z)∈convexHull ℝ K := by
  let b := 2*Real.sqrt 5
  have hb : 0<b := by dsimp [b]; positivity
  have b2 : b^2=20 := by dsimp [b]; rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have d2 := pow_le_pow_left₀ (norm_nonneg _) hdM 2
  have pM : ‖p‖≤M := by nlinarith [sq_nonneg ‖z‖,norm_nonneg p]
  let s : ℝ := if 0≤⟪d,p⟫ then 1 else -1
  have hs : |s|=1 := by dsimp [s]; split_ifs <;> norm_num
  have hs2 := sq_abs s
  rw [hs,one_pow] at hs2
  have sign : 0≤s*⟪d,p⟫ := by dsimp [s]; split_ifs <;> grind
  have gnorm (u : ℝ) (hu : |u|=1) : ‖(2*u) • d+z‖^2=4*‖d‖^2+‖z‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_left,hz,norm_smul,Real.norm_eq_abs,abs_mul,hu]
    norm_num; ring
  constructor
  · let A := b⁻¹ • ((4*s) • d-(2:ℝ) • p)
    let B := (2/b) • ((2*s) • d+z)
    have A2 : ‖(4*s) • d-(2:ℝ) • p‖^2≤(b*M)^2 := by
      rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,hs,mul_pow b M 2,b2]
      norm_num
      nlinarith [sq_nonneg ‖z‖]
    have hA : A∈K := by
      apply ball _ (P.smul_mem _ (P.sub_mem (P.smul_mem _ hd) (P.smul_mem _ hp)))
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb]
      exact le_of_sq_le_sq A2 (by positivity)
    have hB : B∈K := by
      apply graph _ _ hs
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2/b),div_mul_eq_mul_div,
        div_le_iff₀ hb]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,gnorm _ hs,mul_pow M b 2,b2]
      nlinarith [sq_nonneg ‖p‖]
    refine ⟨B,hB,A,hA,?_⟩
    dsimp [A,B]; module
  · let C := convexHull ℝ K
    let q := 3*M-‖p‖
    have qpos : 0<q := by dsimp [q]; linarith
    have bound : 4*‖d‖^2+‖z‖^2≤q^2 := by
      dsimp [q]
      nlinarith [mul_self_nonneg (M-‖p‖),mul_nonneg (sub_nonneg.mpr pM) hm.le]
    have g (u : ℝ) (hu : |u|=1) : (M/q) • ((2*u) • d+z) ∈ C := by
      apply subset_convexHull ℝ K
      apply graph _ _ hu
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hm qpos),div_mul_eq_mul_div,
        div_le_iff₀ qpos]
      exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (by rwa [gnorm _ hu]) qpos.le) hm.le
    have avg := convex_convexHull ℝ K (g 1 (by norm_num)) (g (-1) (by norm_num))
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
    have gz : (M/q) • z ∈ C := by
      convert avg using 1; module
    let P' := (M/‖p‖) • p
    have pp : P'∈C := by
      apply subset_convexHull ℝ K
      apply ball _ (P.smul_mem _ hp)
      by_cases hp0 : ‖p‖=0
      · simp [hp0,hm.le]
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hm.le (norm_nonneg _)),
          div_mul_cancel₀ _ hp0]
    have normP : (‖p‖/(3*M)) • P'=(3:ℝ)⁻¹ • p := by
      by_cases hp0 : p=0
      · simp [P',hp0]
      · dsimp [P']; rw [smul_smul]; congr 1; field_simp [hm.ne',norm_ne_zero_iff.mpr hp0]
    have normZ : (q/(3*M)) • (M/q) • z=(3:ℝ)⁻¹ • z := by
      rw [smul_smul]; congr 1; field_simp [hm.ne',qpos.ne']
    have comb := convex_convexHull ℝ K pp gz (show 0≤‖p‖/(3*M) by positivity)
      (show 0≤q/(3*M) by positivity) (show ‖p‖/(3*M)+q/(3*M)=1 by dsimp [q]; field_simp; ring)
    rwa [normP,normZ,←smul_add] at comb
end Paper.DeepOuter



