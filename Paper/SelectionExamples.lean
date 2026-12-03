import Paper.ScalarSelection
import Paper.JointOuterCoordinates

/-! Two three-dimensional counterexamples for the intermediate spectral selection criteria. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice JointOuter Real
open scoped RealInnerProductSpace
variable {n : ℕ}

theorem coordDiag_symmetric (d : Fin n → ℝ) : (coordDiag d).IsSymmetric := by
  intro x y
  change ⟪coordDiag d x,y⟫=⟪x,coordDiag d y⟫
  simp only [PiLp.inner_apply,Real.inner_apply,diagonal_coordinate]
  apply Finset.sum_congr rfl; intro i _; ring

theorem coordinate_order (d : Fin n → ℝ) (p : Equiv.Perm (Fin n)) (h : Antitone (d ∘ p)) :
    OrderedFrame (coordDiag d) ((EuclideanSpace.basisFun (Fin n) ℝ).reindex p.symm) (d ∘ p) :=
  ⟨OrthonormalBasis.orthonormal _,h,fun i => by
    rw [OrthonormalBasis.reindex_apply,Equiv.symm_symm]; exact Sylvester.diagonal_basis ..⟩

def diagEV (d : Fin n → ℝ) (k : Fin n) := eigenvalue (coordDiag d) (coordDiag_symmetric d) k

theorem pencil_diagonal (W : Endom n) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (O : Space n →L[ℝ] F) (R ε : ℝ) (w d : Fin n → ℝ)
    (prior : (R^2)⁻¹ • W=coordDiag w) (obs : (ε^2)⁻¹ • O.adjoint.comp O=coordDiag d) (θ : ℝ) :
    pencil W O R ε θ=coordDiag (fun i => θ*w i+(1-θ)*d i) := by
  rw [show pencil W O R ε θ= θ • ((R^2)⁻¹ • W)+(1-θ) • ((ε^2)⁻¹ • O.adjoint.comp O) by
    simp only [pencil,smul_smul,div_eq_mul_inv],prior,obs]
  ext x i
  change θ*(coordDiag w x) i + (1-θ)*(coordDiag d x) i=_
  simp only [diagonal_coordinate]; ring

private theorem triplet (a b c : ℝ) (ab : b≤a) (ac : c≤a) :
    diagEV ![a,b,c] 1=max b c := by
  rcases le_total c b with h|h
  · have mon : Antitone (![a,b,c] ∘ (Equiv.refl (Fin 3))) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    simpa [diagEV,max_eq_left h] using eigenvalue_of_frame (coordDiag_symmetric _) (coordinate_order _ _ mon) 1
  · let σ := Equiv.swap (1:Fin 3) 2
    have mon : Antitone (![a,b,c] ∘ σ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σ,Equiv.swap_apply_def]
    simpa [diagEV,σ,max_eq_right h] using eigenvalue_of_frame (coordDiag_symmetric _) (coordinate_order _ _ mon) 1

/-- The true second ordered eigenvalue of the diagonal pencil has a unique strict
minimum at the midpoint of the parameter interval. -/
theorem second_eigenvalue_interior (a b c : ℝ) (ab : b<a) (bc : c<b) :
    let d := fun θ : ℝ => ![a,θ*b+(1-θ)*c,θ*c+(1-θ)*b]
    let f := fun θ => diagEV (d θ) 1
    (∀ θ∈Icc (0:ℝ) 1, f θ=max (θ*b+(1-θ)*c) (θ*c+(1-θ)*b)) ∧
    f (1/2)=(b+c)/2 ∧ (∀ θ∈Icc (0:ℝ) 1, θ≠1/2 → f (1/2)<f θ) := by
  intro d f
  have eq (θ) (h : θ∈Icc (0:ℝ) 1) : f θ=max (θ*b+(1-θ)*c) (θ*c+(1-θ)*b) := by
    apply triplet
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr bc.le)]
    · nlinarith [mul_nonneg h.1 (sub_nonneg.mpr bc.le)]
  have half : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have mid : f (1/2)=(b+c)/2 := by rw [eq _ half]; ring_nf; simp
  refine ⟨eq,mid,fun θ h ne => ?_⟩
  rw [mid,eq _ h]
  rcases lt_or_gt_of_ne ne with cmp|cmp
  · apply lt_max_of_lt_right
    nlinarith [mul_pos (sub_pos.mpr cmp) (sub_pos.mpr bc)]
  · apply lt_max_of_lt_left
    nlinarith [mul_pos (sub_pos.mpr cmp) (sub_pos.mpr bc)]

private theorem repeated (a b : ℝ) :
    diagEV ![a,b,b] 0=max a b ∧ diagEV ![a,b,b] 1=b := by
  rcases le_total b a with h|h
  · have mon : Antitone (![a,b,b] ∘ (Equiv.refl (Fin 3))) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    have ev := eigenvalue_of_frame (coordDiag_symmetric _) (coordinate_order _ _ mon)
    exact ⟨by simpa [diagEV,max_eq_left h] using ev 0,by simpa [diagEV] using ev 1⟩
  · let σ := Equiv.swap (0:Fin 3) 2
    have mon : Antitone (![a,b,b] ∘ σ) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [σ,Equiv.swap_apply_def]
    have ev := eigenvalue_of_frame (coordDiag_symmetric _) (coordinate_order _ _ mon)
    exact ⟨by simpa [diagEV,max_eq_right h,σ] using ev 0,by simpa [diagEV,σ,Equiv.swap_apply_def] using ev 1⟩

def dimensionExample (θ : ℝ) : Fin 3 → ℝ :=
  ![θ*((1+8/√3)/(1+2/√3)), θ/(1+2/√3)+(1-θ)*(5/2), θ/(1+2/√3)+(1-θ)*(5/2)]

/-- The one-dimensional objective is uniquely maximized at one, the
two-dimensional objective at zero. The two indicated extremizing coordinate spans are not nested. -/
theorem non_nested_targets :
    let d := dimensionExample
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let rev := e.reindex (Equiv.swap (0:Fin 3) 2)
    (∀ θ∈Icc (0:ℝ) 1, θ≠1 → diagEV (d θ) 0 < diagEV (d 1) 0) ∧
    (∀ θ∈Icc (0:ℝ) 1, θ≠0 → diagEV (d θ) 1 < diagEV (d 0) 1) ∧
    OrderedFrame (coordDiag (d 1)) e (d 1) ∧ OrderedFrame (coordDiag (d 0)) rev ((d 0) ∘ (Equiv.swap 0 2)) ∧
    ¬leadingSpan e 0≤leadingSpan rev 1 := by
  intro d e rev
  let a := (1+8/√3)/(1+2/√3)
  let b := (1+2/√3)⁻¹
  have root := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have root₂ := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have ap : (5/2:ℝ)<a := by dsimp [a]; field_simp; nlinarith
  have bp : b<5/2 := by dsimp [b]; rw [←one_div]; apply (div_lt_iff₀ (by positivity)).mpr; nlinarith [show 0<(2:ℝ)/√3 by positivity]
  let l := fun θ : ℝ => θ*b+(1-θ)*(5/2)
  have eq θ : d θ=![θ*a,l θ,l θ] := by simp [d,dimensionExample,l,a,b,div_eq_mul_inv]
  have E (θ) := repeated (θ*a) (l θ)
  have d1 : d 1=![a,b,b] := by simp [eq,l]
  have d0 : d 0=![(0:ℝ),5/2,5/2] := by simp [eq,l]
  have ev1 : diagEV (d 1) 0=a := by rw [d1,(repeated ..).1,max_eq_left (bp.le.trans ap.le)]
  have ev0 : diagEV (d 0) 1=5/2 := by rw [d0,(repeated ..).2]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro θ h ne; rw [ev1,eq,(E θ).1,max_lt_iff]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne h.2 ne)) (by linarith : 0<a)]
    · dsimp [l]; nlinarith [mul_nonneg h.1 (sub_nonneg.mpr bp.le)]
  · intro θ h ne; rw [ev0,eq,(E θ).2]; dsimp [l]
    nlinarith [mul_pos (lt_of_le_of_ne h.1 (Ne.symm ne)) (sub_pos.mpr bp)]
  · rw [d1]; refine ⟨e.orthonormal,?_,fun i => Sylvester.diagonal_basis _ _ i⟩
    intro i j hl; fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  · rw [d0]
    have eq : Equiv.symm (Equiv.swap (0:Fin 3) 2)=Equiv.swap 0 2 := Equiv.symm_swap ..
    apply (eq ▸ coordinate_order _ _ ?_)
    intro i j hl; fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def] <;> norm_num
  · intro inc
    have z := (mem_leadingSpan_iff rev.orthonormal 1 _).mp (inc (Submodule.subset_span
      (show e 0 ∈ e '' Iic (0:Fin 3) from ⟨0,show (0:Fin 3)≤0 from le_rfl,rfl⟩))) 2 (by decide)
    change ⟪rev 2,e 0⟫=0 at z
    simp [rev,OrthonormalBasis.reindex_apply,e,EuclideanSpace.basisFun_apply] at z
end Paper.Target
