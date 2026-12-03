import Paper.HyperplaneEnergyAverage

/-! Supporting contacts for a finite family of hyperplane balls. -/
noncomputable section
namespace Paper.HyperplaneEnergy
open Set
open scoped RealInnerProductSpace
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One supporting contact lies in the direction of the projection of the
supporting normal onto its hyperplane. -/
private theorem contact_projection {ℓ n x : E} {h : ℝ}
    (hℓ : ‖ℓ‖=1) (hn : ‖n‖=1) (hx : ‖x‖≤1) (hxn : ⟪x,n⟫=0)
    (hh : 0<h) (hsat : ⟪ℓ,x⟫=h)
    (hsup : ∀ y : E, ⟪y,n⟫=0 → ‖y‖≤1 → ⟪ℓ,y⟫≤h) :
    h • x = ℓ-⟪ℓ,n⟫ • n ∧ h^2+⟪ℓ,n⟫^2=1 := by
  let t := ⟪ℓ,n⟫
  let p := ℓ-t • n
  have pn : ⟪p,n⟫=0 := by simp [p,t,inner_sub_left,real_inner_smul_left,hn]
  have nx : ⟪n,x⟫=0 := by rwa [real_inner_comm]
  have np : ⟪n,p⟫=0 := by rwa [real_inner_comm]
  have px : ⟪p,x⟫=h := by simp [p,inner_sub_left,real_inner_smul_left,nx,hsat]
  have pℓ : ⟪ℓ,p⟫=‖p‖^2 := by
    calc ⟪ℓ,p⟫ = ⟪p+t • n,p⟫ := by rw [show p+t • n=ℓ from sub_add_cancel _ _]
         _ = _ := by rw [inner_add_left,real_inner_smul_left,np]; simp
  have hp : h ≤ ‖p‖ := by
    calc h = ⟪p,x⟫ := px.symm
         _ ≤ ‖p‖*‖x‖ := real_inner_le_norm _ _
         _ ≤ ‖p‖ := mul_le_of_le_one_right (norm_nonneg _) hx
  have pos := hh.trans_le hp
  have normp : ‖p‖=h := by
    have he := hsup (‖p‖⁻¹ • p) (by simp [real_inner_smul_left,pn]) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne'])
    rw [real_inner_smul_right,pℓ] at he
    have e : ‖p‖⁻¹*‖p‖^2=‖p‖ := by field_simp
    rw [e] at he
    exact he.antisymm hp
  have prox : ‖p-h • x‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,real_inner_smul_right,px,normp,norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg h)]
  have hpeq : p=h • x := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p-h • x)]))
  refine ⟨hpeq.symm,?_⟩
  have P2 := congrArg (fun r : ℝ => r^2) normp
  change ‖ℓ-t • n‖^2 = h^2 at P2
  rw [norm_sub_sq_real,real_inner_smul_right,hℓ,norm_smul,Real.norm_eq_abs,hn,mul_one,sq_abs] at P2
  change h^2+t^2=1
  change 1^2-2*(t*t)+t^2=h^2 at P2
  linarith

/-- Two of the original contact hyperplanes contain low-energy summands of
the weighted contact vector, for every finite supporting distribution. -/
theorem contact_decomposition (α : ι→ℝ) (hα : ∀ i, 0<α i) (h1 : ∑ i, α i=1)
    (n x : ι→E) (ℓ : E) {h : ℝ} (hℓ : ‖ℓ‖=1) (hh : 0<h)
    (hn : ∀ i, ‖n i‖=1) (hx : ∀ i, ‖x i‖≤1) (hxn : ∀ i, ⟪x i,n i⟫=0)
    (hsat : ∀ i, ⟪ℓ,x i⟫=h)
    (hsup : ∀ i y, ⟪y,n i⟫=0 → ‖y‖≤1 → ⟪ℓ,y⟫≤h) :
    ∃ i j : ι, ∃ p q : E, ⟪p,n i⟫=0 ∧ ⟪q,n j⟫=0 ∧ mean α x=p+q ∧ ‖p‖^2+‖q‖^2<1 := by
  classical
  let N := fun i => if 0≤⟪ℓ,n i⟫ then n i else -n i
  have Norm (i) : ‖N i‖=1 := by dsimp [N]; split <;> simp [hn]
  have flip (i) (y : E) : ⟪y,N i⟫=0 ↔ ⟪y,n i⟫=0 := by dsimp [N]; split <;> simp
  have orient (i) : 0≤⟪ℓ,N i⟫ := by dsimp [N]; split <;> simp_all; linarith
  have contact (i) := contact_projection hℓ (Norm i) (hx i) ((flip i _).mpr (hxn i)) hh
    (hsat i) (fun y hy hz => hsup i y ((flip i y).mp hy) hz)
  let c := Real.sqrt (1-h^2)
  have dotn (i) : ⟪ℓ,N i⟫=c := by
    dsimp only [c]
    rw [show 1-h^2=⟪ℓ,N i⟫^2 by linarith [(contact i).2],Real.sqrt_sq (orient i)]
  have cs : h^2+c^2=1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    simpa [dotn] using (contact i).2
  let w := fun i => h⁻¹ • (N i-c • ℓ)
  have nw (i) : N i=c • ℓ+h • w i := by
    simp [w,smul_smul,hh.ne']
  have perp (i) : ⟪ℓ,w i⟫=0 := by
    simp [w,real_inner_smul_right,inner_sub_right,dotn,hℓ]
  have unit (i) : ‖w i‖=1 := by
    have e : ‖N i‖^2=1 := by simp [Norm]
    rw [nw,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,perp,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,hℓ,mul_one,sq_abs,mul_pow,sq_abs] at e
    have sq : ‖w i‖^2=1 := by
      apply mul_left_cancel₀ (sq_pos_of_pos hh).ne' (b:=‖w i‖^2) (c:=1)
      linarith
    nlinarith [norm_nonneg (w i)]
  have xx (i) : x i=h • ℓ-c • w i := by
    have e := (contact i).1
    rw [dotn,nw] at e
    apply (smul_right_injective E hh.ne')
    change h • x i = h • (h • ℓ-c • w i)
    rw [e]
    calc ℓ-c • (c • ℓ+h • w i) = (1-c^2) • ℓ-(h*c) • w i := by module
         _ = _ := by rw [show 1-c^2=h^2 by linarith]; module
  let z := mean α w
  have vz : mean α x = h • ℓ-c • z := by
    simp only [mean,xx,smul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_smul,h1,one_smul]
    congr 1
    dsimp [z,mean]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have pz : ⟪ℓ,z⟫=0 := by simp [z,mean,inner_sum,real_inner_smul_right,perp]
  have vnorm : ‖mean α x‖≤1 := calc
    _ ≤ ∑ i, ‖α i • x i‖ := norm_sum_le _ _
    _ ≤ ∑ i, α i := Finset.sum_le_sum fun i _ => by
      simpa [norm_smul,Real.norm_eq_abs,abs_of_pos (hα i)] using mul_le_of_le_one_right (hα i).le (hx i)
    _ = _ := h1
  have v2 : ‖mean α x‖^2=h^2+c^2*‖z‖^2 := by
    simp [vz,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,pz,norm_smul,
      Real.norm_eq_abs,hℓ,mul_pow]
  have nn (i j) : ⟪N i,N j⟫=c^2+h^2*⟪w i,w j⟫ := by
    rw [nw,nw]
    have wl : ⟪w i,ℓ⟫=0 := by rw [real_inner_comm,perp]
    simp [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      perp,wl,norm_smul,Real.norm_eq_abs,hℓ]; ring
  have vn (i) : ⟪mean α x,N i⟫=h*c*(1-⟪z,w i⟫) := by
    rw [vz,nw]
    have zl : ⟪z,ℓ⟫=0 := by rwa [real_inner_comm]
    simp [inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,perp,
      zl,hℓ]; ring
  obtain ⟨i,j,p,q,hp,hq,he,energy⟩ := select_pair α (fun i => (hα i).le) h1 N w (mean α x)
    cs Norm unit vnorm v2 nn vn
  exact ⟨i,j,p,q,(flip i p).mp hp,(flip j q).mp hq,he,energy⟩

end Paper.HyperplaneEnergy
