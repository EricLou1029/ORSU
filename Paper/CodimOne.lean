import Paper.Model
import Paper.StrictEnergy
import ScalarPrice

/-! Corollary 6.6. The last vector of an admissible ordered
eigenframe is the unit normal to the retained codimension-one plane. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace ENNReal
variable {n : ℕ} {A : Endom (n+2)} {δ M : ℝ}

/-- Zero-based cutoff for retaining all but one coordinate. -/
def codimCut (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩

def codimNormals (A : Endom (n+2)) (δ : ℝ) : Set (Space (n+2)) :=
  {u | ∃ C : Endom (n+2), C.IsPositive ∧ ‖C-A‖≤δ ∧ ∃ v a,
    OrderedFrame C v a ∧ u=v (Fin.last (n+1))}

theorem codimNormals_nonempty (hA : A.IsPositive) (hδ : 0≤δ) :
    (codimNormals A δ).Nonempty := by
  have hS := hA.toLinearMap.isSymmetric
  have dim : Module.finrank ℝ (Space (n+2)) = n+2 := finrank_euclideanSpace_fin
  let v := hS.eigenvectorBasis dim
  exact ⟨_,A,hA,by simpa using hδ,v,hS.eigenvalues dim,
    ⟨v.orthonormal,hS.eigenvalues_antitone dim,hS.apply_eigenvectorBasis dim⟩,rfl⟩

theorem codimNormals_unit {u : Space (n+2)} (hu : u ∈ codimNormals A δ) : ‖u‖=1 := by
  obtain ⟨_,_,_,v,a,hf,rfl⟩ := hu
  exact hf.1.norm_eq_one _

theorem mem_codimOne_iff {x : Space (n+2)} :
    x ∈ covarianceClass A (codimCut n) δ M ↔
      ‖x‖≤M ∧ ∃ u ∈ codimNormals A δ, ⟪x,u⟫=0 := by
  constructor
  · rintro ⟨hs,C,hC,hd,v,a,he,hx⟩
    refine ⟨hs,v (Fin.last _),⟨C,hC,hd,v,a,he,rfl⟩,?_⟩
    rw [real_inner_comm]
    exact hx _ (by show n < n+1; omega)
  · rintro ⟨hs,u,⟨C,hC,hd,v,a,he,rfl⟩,hx⟩
    refine ⟨hs,C,hC,hd,v,a,he,fun i hi => ?_⟩
    have eq : i = Fin.last (n+1) := Fin.ext (by
      change n < i.val at hi
      have := i.isLt
      change i.val = n+1
      omega)
    rw [eq,real_inner_comm]; exact hx

/-- At zero amplitude the unique model state is zero, and the scalar price is one. -/
theorem covariance_zero_amplitude {N : ℕ} {B : Endom N} (k : Fin N)
    (hB : B.IsPositive) (hδ : 0 ≤ δ) :
    covarianceClass B k δ 0 = {0} ∧ allPrice (covarianceClass B k δ 0)=1 := by
  let K := covarianceClass B k δ 0
  have hz : (0 : Space N) ∈ K := zero_mem_covarianceClass hB hδ le_rfl
  have e : K = {0} := by
    ext x; constructor
    · exact fun hx => norm_eq_zero.mp ((hx.1).antisymm (norm_nonneg _))
    · rintro rfl; exact hz
  have p := exact_scalar_linearization_price (K:=K) covarianceClass_compact ⟨0,hz⟩
    (fun _ => covarianceClass_neg) covarianceClass_star
  refine ⟨e,?_⟩
  rw [p.1,p.2.1]
  apply le_antisymm
  · have hd : ∀ x ∈ convexHull ℝ K, (1:ℝ)⁻¹ • x ∈ halfDiff K := by
      rw [e,convexHull_singleton]
      rintro _ rfl
      simp only [smul_zero]
      exact halfDiff_zero (singleton_nonempty _)
    have hi := iInf_le (fun b : {b : ℝ // 1≤b ∧ ∀ x ∈ convexHull ℝ K, b⁻¹ • x ∈ halfDiff K} =>
      ENNReal.ofReal b.val) ⟨1,le_rfl,hd⟩
    simpa [dilationPrice] using hi
  · apply le_iInf; intro b; simpa using ENNReal.ofReal_le_ofReal b.property.1

/-- Corollary 6.6 for positive amplitude. Both summands lie in the original
state class and have strictly sub-amplitude total energy. -/
theorem codimOne_energy_price (hA : A.IsPositive) (hδ : 0≤δ) (hM : 0<M) :
    let K := covarianceClass A (codimCut n) δ M
    (∀ v ∈ convexHull ℝ K, ∃ x ∈ K, ∃ y ∈ K, v=x+y ∧ ‖x‖^2+‖y‖^2<M^2) ∧
      allPrice K ≤ 2 := by
  let K := covarianceClass A (codimCut n) δ M
  let S := HyperplaneEnergy.slices (codimNormals A δ)
  let f : Space (n+2) →ₗ[ℝ] Space (n+2) := M⁻¹ • LinearMap.id
  have incl : K ⊆ f ⁻¹' convexHull ℝ S := by
    intro x hx
    obtain ⟨hn,u,hu,ho⟩ := mem_codimOne_iff.mp hx
    apply subset_convexHull
    change ‖M⁻¹ • x‖≤1 ∧ ∃ u∈codimNormals A δ, ⟪M⁻¹ • x,u⟫=0
    refine ⟨?_,u,hu,by simp [real_inner_smul_left,ho]⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)]
    calc M⁻¹*‖x‖ ≤ M⁻¹*M := mul_le_mul_of_nonneg_left hn (inv_pos.mpr hM).le
         _ = 1 := inv_mul_cancel₀ hM.ne'
  have decomp (v) (hv : v ∈ convexHull ℝ K) :
      ∃ x ∈ K, ∃ y ∈ K, v=x+y ∧ ‖x‖^2+‖y‖^2<M^2 := by
    have hnorm : M⁻¹ • v ∈ convexHull ℝ S :=
      convexHull_min incl ((convex_convexHull ℝ S).linear_preimage f) hv
    obtain ⟨u,hu,w,hw,x,y,hx,hy,he,hen⟩ :=
      HyperplaneEnergy.strict_energy (codimNormals_nonempty hA hδ) (fun _ => codimNormals_unit) hnorm
    have member (p q : Space (n+2)) (hn : q ∈ codimNormals A δ)
        (ho : ⟪p,q⟫=0) (hp : ‖p‖^2<1) : M • p ∈ K := by
      apply mem_codimOne_iff.mpr
      refine ⟨?_,q,hn,by simp [real_inner_smul_left,ho]⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hM]
      exact mul_le_of_le_one_right hM.le (by nlinarith)
    refine ⟨_,member x u hu hx (by linarith [sq_nonneg ‖y‖]),
      _,member y w hw hy (by linarith [sq_nonneg ‖x‖]),?_,?_⟩
    · simpa [smul_smul,smul_add,hM.ne'] using congrArg (fun p : Space (n+2) => M • p) he
    · simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hM,mul_pow,mul_add] using
        mul_lt_mul_of_pos_left hen (sq_pos_of_pos hM)
  refine ⟨decomp,?_⟩
  have p := exact_scalar_linearization_price (K:=K) covarianceClass_compact
    ⟨0,zero_mem_covarianceClass hA hδ hM.le⟩ (fun _ => covarianceClass_neg) covarianceClass_star
  rw [p.1,p.2.1]
  have half (v) (hv : v ∈ convexHull ℝ K) : (2:ℝ)⁻¹ • v ∈ halfDiff K := by
    obtain ⟨x,hx,y,hy,he,_⟩ := decomp v hv
    exact ⟨x,hx,-y,covarianceClass_neg hy,by simp [he]⟩
  have hi := iInf_le (fun b : {b : ℝ // 1≤b ∧ ∀ x ∈ convexHull ℝ K, b⁻¹ • x ∈ halfDiff K} =>
    ENNReal.ofReal b.val) ⟨2,by norm_num,half⟩
  simpa [dilationPrice] using hi

end Paper
