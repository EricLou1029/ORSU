import Paper.CubeRisk
import Paper.RescaledTail
import Paper.CauchyMoment

/-! Exact normalization of the Cauchy and covariance cube images. -/
noncomputable section
namespace Paper.CubeRecovery
open Set ScalarPrice SpectralRecovery ExactLifts Real
open scoped Pointwise
variable {s n d : ℕ}

def cubeConstant : ℝ := 13/(259*√5)

theorem cubeConstant_gt : (1:ℝ)/64<cubeConstant := by
  rw [cubeConstant,lt_div_iff₀ (by positivity)]
  have root : √5≤3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith

theorem cubeConstant_le_one : cubeConstant≤1 := by
  rw [cubeConstant,div_le_iff₀ (by positivity),one_mul]
  have root : 1≤√5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

theorem scale_cube (d : ℕ) (a : ℝ) {t : ℝ} (ht : 0<t) :
    t • cube d a = cube d (t*a) := by
  ext z; constructor
  · rintro ⟨x,hx,rfl⟩ i
    change |t*x i|≤t*a; rw [abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hx i) ht.le
  · intro h
    refine ⟨t⁻¹ • z,fun i => ?_,smul_inv_smul₀ ht.ne' z⟩
    change |t⁻¹*z i|≤a; rw [abs_mul,abs_of_pos (inv_pos.mpr ht),←div_eq_inv_mul,div_le_iff₀ ht,mul_comm]
    exact h i

theorem cauchy_cube_unit {K : Set (Space s)} (Q : Space s →L[ℝ] Space d)
    (low : cube d (13/256) ⊆ Q '' K) (up : Q '' K ⊆ cube d (259/256)) :
    cube d (13/259) ⊆ ((256/259 : ℝ) • Q) '' K ∧ ((256/259 : ℝ) • Q) '' K ⊆ cube d 1 := by
  let b := (256/259:ℝ)
  have eq : (b • Q) '' K=b • (Q '' K) := by ext; simp [Set.mem_smul_set,Set.mem_image]
  change cube d (13/259) ⊆ (b • Q) '' K ∧ (b • Q) '' K ⊆ cube d 1
  rw [eq]
  have bd : 0<b := by norm_num [b]
  constructor
  · have h := Set.smul_set_mono (a:=b) low
    rw [scale_cube _ _ bd] at h
    norm_num [b] at h; exact h
  · have h := Set.smul_set_mono (a:=b) up
    rw [scale_cube _ _ bd] at h
    norm_num [b] at h; exact h

theorem covariance_cube_unit {K : Set (Space n)} {S : Set (Space s)}
    (Q₀ : Space n →L[ℝ] Space s) {scale : ℝ} (strict : 2/√5<scale)
    (inside : scale • S ⊆ Q₀ '' K) (outside : Q₀ '' K ⊆ (2:ℝ) • S)
    (P : Space s →L[ℝ] Space d) (normP : ‖P‖≤1/256)
    (low : cube d (13/256) ⊆ P '' S) (up : P '' S ⊆ cube d (259/256)) :
    let Q := (128/259:ℝ) • P.comp Q₀
    ‖Q‖ ≤ ‖Q₀‖/518 ∧ cube d cubeConstant ⊆ Q '' K ∧ Q '' K ⊆ cube d 1 := by
  intro Q
  let b := (128/259:ℝ)
  have bp : 0<b := by norm_num [b]
  have st : 0<scale := (by positivity : (0:ℝ)<2/√5).trans strict
  have norm : ‖Q‖≤‖Q₀‖/518 := by
    change ‖b • P.comp Q₀‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos bp]
    have h := (P.opNorm_comp_le Q₀).trans (mul_le_mul_of_nonneg_right normP (norm_nonneg _))
    dsimp [b]; linarith
  refine ⟨norm,?_,?_⟩
  · intro z hz
    have inner : z∈cube d ((b*scale)*(13/256)) := by
      intro i; apply (hz i).trans
      have h := mul_le_mul_of_nonneg_left strict.le (show 0≤b*(13/256) by positivity)
      dsimp only [cubeConstant,b] at *; calc 13/(259*√5) = 128/259*(13/256)*(2/√5) := by ring
                                      _ ≤ _ := by linarith only [h]
    rw [←scale_cube _ _ (mul_pos bp st)] at inner
    obtain ⟨y,hy,rfl⟩ := inner
    obtain ⟨u,hu,rfl⟩ := low hy
    obtain ⟨x,hx,eq⟩ := inside (Set.smul_mem_smul_set hu)
    refine ⟨x,hx,?_⟩
    change b • P (Q₀ x)=(b*scale) • P u
    rw [eq,map_smul,smul_smul]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,eq⟩ := outside (mem_image_of_mem Q₀ hx)
    have pp := up (mem_image_of_mem P hu)
    have mem := Set.smul_mem_smul_set (a:=b*2) pp
    rw [scale_cube _ _ (mul_pos bp (by norm_num))] at mem
    change b • P (Q₀ x)∈cube d 1
    rw [←eq,map_smul,smul_smul]
    exact (show b*2*(259/256)=1 by norm_num [b]) ▸ mem
end Paper.CubeRecovery
