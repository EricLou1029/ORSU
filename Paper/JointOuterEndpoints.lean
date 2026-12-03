import Paper.GraphRealization
import ScalarPrice.Geometry

/-! Endpoint estimates in Appendix F for the factor-three realization. -/
noncomputable section
namespace Paper.JointOuter
open ScalarPrice PaperGeometry
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The two graph endpoints obey the original amplitude bound after division
by three. The estimate uses both Xd=z and the joint norm bound on (p,z). -/
theorem endpoint_norm {X : E →L[ℝ] F} (hX : ‖X‖≤1) {p d : E} {z : F} {M : ℝ}
    (hM : 0≤M) (hpd : ‖p‖^2+‖z‖^2≤M^2) (hd : ‖d‖≤M) (hz : X d=z) :
    ‖(WithLp.toLp 2 (p+(2:ℝ) • d,z+(2:ℝ)⁻¹ • X p) : HilbertPair E F)‖ ≤ 3*M := by
  let s := ‖z‖
  let w := ‖p-d‖
  have hs : 0≤s := norm_nonneg _
  have hw : 0≤w := norm_nonneg _
  have con (x) : ‖X x‖≤‖x‖ := (X.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hX)
  have hp : ‖X p‖≤s+w := by
    have eq : X p=z+X (p-d) := by rw [←hz,map_sub]; abel
    calc _ = ‖z+X (p-d)‖ := congrArg norm eq
         _ ≤ ‖z‖+‖X (p-d)‖ := norm_add_le _ _
         _ ≤ _ := add_le_add le_rfl (con (p-d))
  have tail : ‖z+(2:ℝ)⁻¹ • X p‖≤s+(s+w)/2 := by
    calc _ ≤ ‖z‖+‖(2:ℝ)⁻¹ • X p‖ := norm_add_le _ _
         _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]; change s+_≤_; linarith
  have front : ‖p+(2:ℝ) • d‖^2 = ‖p‖^2+2*(‖p‖^2+‖d‖^2-w^2)+4*‖d‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    dsimp [w]; rw [norm_sub_sq_real]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖p+(2:ℝ) • d‖^2+‖z+(2:ℝ)⁻¹ • X p‖^2 ≤ (3*M)^2
  rw [front]
  have d2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  change ‖p‖^2+s^2≤M^2 at hpd
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) tail 2,sq_nonneg (s-w),sq_nonneg w]

/-- If the two compatible graph balls lie in the state class, a point
with a simultaneous contraction factor lies in three times its half-difference. -/
theorem joint_graph_half {X : E →L[ℝ] F} {K : Set (HilbertPair E F)}
    (hX : ‖X‖≤1) {p d : E} {z : F} {M : ℝ}
    (hM : 0≤M) (hpd : ‖p‖^2+‖z‖^2≤M^2) (hd : ‖d‖≤M) (hz : X d=z)
    (hg : ∀ (u : E) (t : ℝ), |t|=1/2 →
      ‖(WithLp.toLp 2 (u,t • X u) : HilbertPair E F)‖≤M →
      WithLp.toLp 2 (u,t • X u)∈K) :
    (3:ℝ)⁻¹ • WithLp.toLp 2 (p,z) ∈ halfDiff K := by
  let B := fun (q : E) => (WithLp.toLp 2 (q+(2:ℝ) • d,z+(2:ℝ)⁻¹ • X q) : HilbertPair E F)
  let P := (3:ℝ)⁻¹ • B p
  let N : HilbertPair E F := WithLp.toLp 2 ((3:ℝ)⁻¹ • (-p+(2:ℝ) • d),-(3:ℝ)⁻¹ • (z+(2:ℝ)⁻¹ • X (-p)))
  have bp : ‖P‖≤M := by
    change ‖(3:ℝ)⁻¹ • B p‖≤M
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have hh : ‖B p‖≤3*M := endpoint_norm hX hM hpd hd hz
    linarith
  have nn : ‖N‖ = (3:ℝ)⁻¹ * ‖B (-p)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,WithLp.prod_norm_sq_eq_of_L2]
    change ‖(3:ℝ)⁻¹ • (-p+(2:ℝ) • d)‖^2+‖-(3:ℝ)⁻¹ • (z+(2:ℝ)⁻¹ • X (-p))‖^2 =
      (3:ℝ)⁻¹^2*(‖-p+(2:ℝ) • d‖^2+‖z+(2:ℝ)⁻¹ • X (-p)‖^2)
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : 0<(3:ℝ)⁻¹),mul_pow,mul_add]
  have bn : ‖N‖≤M := by
    rw [nn]
    have hpm : ‖-p‖^2+‖z‖^2≤M^2 := by simpa using hpd
    have hh : ‖B (-p)‖≤3*M := endpoint_norm hX hM hpm hd hz
    linarith
  have eqP : P=WithLp.toLp 2 (P.fst,(1/2:ℝ) • X P.fst) := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · rfl
    · change (3:ℝ)⁻¹ • (z+(2:ℝ)⁻¹ • X p) = (1/2:ℝ) • X ((3:ℝ)⁻¹ • (p+(2:ℝ) • d))
      rw [map_smul,map_add,map_smul,hz]; module
  have eqN : N=WithLp.toLp 2 (N.fst,(-1/2:ℝ) • X N.fst) := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · rfl
    · change -(3:ℝ)⁻¹ • (z+(2:ℝ)⁻¹ • X (-p)) = (-1/2:ℝ) • X ((3:ℝ)⁻¹ • (-p+(2:ℝ) • d))
      rw [map_smul,map_add,map_smul,hz]; module
  have hpK : P∈K := by
    rw [eqP]
    apply hg _ _ (by norm_num)
    rwa [←eqP]
  have hnK : N∈K := by
    rw [eqN]
    apply hg _ _ (by norm_num)
    rwa [←eqN]
  refine ⟨P,hpK,N,hnK,?_⟩
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · change (3:ℝ)⁻¹ • p = (2:ℝ)⁻¹ • ((3:ℝ)⁻¹ • (p+(2:ℝ) • d) - (3:ℝ)⁻¹ • (-p+(2:ℝ) • d))
    module
  · change (3:ℝ)⁻¹ • z = (2:ℝ)⁻¹ • ((3:ℝ)⁻¹ • (z+(2:ℝ)⁻¹ • X p) - -(3:ℝ)⁻¹ • (z+(2:ℝ)⁻¹ • X (-p)))
    rw [map_neg]; module

end Paper.JointOuter
