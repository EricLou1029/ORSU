import Paper.HyperplaneEnergy

/-! Finite independent contact moments in Appendix E. -/
noncomputable section
namespace Paper.HyperplaneEnergy
open Set
open scoped RealInnerProductSpace
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mean (α : ι → ℝ) (w : ι → E) : E := ∑ i, α i • w i

private def avg (α : ι → ℝ) (u : ι → ℝ) := ∑ i, α i * u i

private def iid (α : ι → ℝ) (q : ι → ι → ℝ) := avg α fun i => avg α (q i)

private theorem avg_const (α : ι → ℝ) (h : ∑ i, α i = 1) (r : ℝ) :
    avg α (fun _ => r) = r := by simp [avg,← Finset.sum_mul,h]

private theorem avg_mul (α : ι → ℝ) (r : ℝ) (f : ι → ℝ) :
    avg α (fun i => r*f i) = r*avg α f := by
  unfold avg; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring

private theorem avg_mono {α f g : ι → ℝ} (hw : ∀ i, 0 ≤ α i) (h : ∀ i, f i ≤ g i) :
    avg α f ≤ avg α g := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

private theorem iid_swap (α : ι → ℝ) (q : ι → ι → ℝ) :
    iid α (fun i j => q j i) = iid α q := by
  simp only [iid,avg,Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

private theorem inner_mean (α : ι → ℝ) (w : ι → E) (x : E) :
    ⟪x,mean α w⟫ = avg α (fun i => ⟪x,w i⟫) := by
  simp [mean,avg,inner_sum,real_inner_smul_right]

private theorem mean_sq_bound {α : ι → ℝ} (hw : ∀ i, 0 ≤ α i)
    (h1 : ∑ i, α i = 1) (x : ι → E) : ‖mean α x‖^2 ≤ avg α (fun i => ‖x i‖^2) := by
  let m := mean α x
  have h : 0 ≤ ∑ i, α i*‖x i-m‖^2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have e : ∑ i, α i*⟪x i,m⟫ = ‖m‖^2 := by
    rw [←real_inner_self_eq_norm_sq]
    conv_rhs => lhs; dsimp [m,mean]
    simp [sum_inner,real_inner_smul_left]
  have expand : ∑ i, α i*‖x i-m‖^2 =
      (∑ i, α i*‖x i‖^2) - 2*(∑ i, α i*⟪x i,m⟫) + (∑ i, α i)*‖m‖^2 := by
    rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [norm_sub_sq_real]; ring
  rw [expand,e,h1,one_mul] at h
  change ‖m‖^2 ≤ ∑ i, α i*‖x i‖^2
  linarith

private def iidMap (α : ι → ℝ) : (ι → ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := iid α
  map_add' := by intro f g; simp [iid,avg,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    change avg α (fun i => avg α (fun j => c*f i j)) = c*iid α f
    simp only [avg_mul,iid]

private theorem avg_numerator {α : ι → ℝ} (hw : ∀ i, 0 ≤ α i) (h1 : ∑ i, α i = 1)
    (w : ι → E) (hu : ∀ i, ‖w i‖=1) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let z := mean α w
    let a := ‖z‖^2
    let u := fun i => ⟪z,w i⟫
    let t := fun i j => ⟪w i,w j⟫
    iid α (fun i j =>
      θ*((1-u i)^2+(1-u j)^2 + 2*(θ+(1-θ)*t i j)*(1-u i)*(1-u j)) -
        (1+θ-θ*a)*(1+θ-2*θ*t i j-(1-θ)*(t i j)^2)) ≤ 0 := by
  dsimp only
  let z := mean α w
  let a := ‖z‖^2
  let u := fun i => ⟪z,w i⟫
  let t := fun i j => ⟪w i,w j⟫
  let b := avg α fun i => (u i)^2
  let f := iid α fun i j => (t i j)^2
  let s := mean α fun i => (u i) • w i
  let g := ‖s‖^2
  have mu : avg α u = a := by
    change avg α (fun i => ⟪z,w i⟫) = ‖z‖^2
    rw [←inner_mean,real_inner_self_eq_norm_sq]
  have mt (i) : avg α (t i)=u i := by
    change avg α (fun j => ⟪w i,w j⟫) = _
    rw [←inner_mean,real_inner_comm]
  have right_t (i) : avg α (fun j => (u j)*t i j) = ⟪w i,s⟫ := by
    rw [inner_mean]; simp [real_inner_smul_right,t]
  have ba : b ≤ a := by
    rw [← avg_const α h1 a]
    apply avg_mono hw; intro i
    have hi := abs_real_inner_le_norm z (w i)
    rw [hu,mul_one] at hi
    simpa [u,a] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  have fa : f ≤ 1 := by
    rw [← avg_const α h1 1]
    apply avg_mono hw; intro i
    rw [← avg_const α h1 1]
    apply avg_mono hw; intro j
    have hi := abs_real_inner_le_norm (w i) (w j)
    rw [hu,hu,mul_one] at hi
    simpa [t] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  have gb : g ≤ b := by
    simpa [g,s,b,norm_smul,Real.norm_eq_abs,hu] using mean_sq_bound hw h1 (fun i => (u i) • w i)
  let U : ι→ι→ℝ := fun i _ => u i
  let V : ι→ι→ℝ := fun _ j => u j
  let T := t
  let P := iidMap α
  have eval (q : ι→ι→ℝ) : P q = iid α q := rfl
  have m1 : P 1 = 1 := by
    change avg α (fun _ => avg α (fun _ => 1)) = 1
    simp [avg_const α h1]
  have mU : P U = a := by simp [eval,U,iid,avg_const α h1,mu]
  have mV : P V = a := by simp [eval,V,iid,mu,avg_const α h1]
  have mT : P T = a := by simp [eval,T,iid,mt,mu]
  have mUU : P (U^2) = b := by
    change avg α (fun i => avg α (fun _ => (u i)^2)) = b
    simp [avg_const α h1,b]
  have mVV : P (V^2) = b := by
    change avg α (fun _ => b) = b
    exact avg_const α h1 b
  have mUV : P (U*V) = a^2 := by
    change avg α (fun i => avg α (fun j => u i*u j)) = a^2
    simp only [avg_mul,mu]; simp_rw [mul_comm (u _) a]; rw [avg_mul,mu,pow_two]
  have mUT : P (U*T) = b := by
    change avg α (fun i => avg α (fun j => u i*t i j)) = b
    simp only [avg_mul,mt]; simp [b,pow_two]
  have mVT : P (V*T) = b := by
    rw [←mUT,eval,eval,←iid_swap α (U*T)]
    congr 1; funext i j
    change u j*⟪w i,w j⟫ = u j*⟪w j,w i⟫
    rw [real_inner_comm]
  have mTT : P (T^2) = f := rfl
  have mUVT : P (U*(V*T)) = g := by
    change avg α (fun i => avg α (fun j => u i*(u j*t i j))) = ‖s‖^2
    simp only [avg_mul,right_t]
    rw [←real_inner_self_eq_norm_sq]
    conv_rhs => lhs; dsimp only [s,mean]
    simp [sum_inner,real_inner_smul_left,avg]
  let q : ι→ι→ℝ := fun i j =>
    θ*((1-u i)^2+(1-u j)^2 + 2*(θ+(1-θ)*t i j)*(1-u i)*(1-u j)) -
        (1+θ-θ*a)*(1+θ-2*θ*t i j-(1-θ)*(t i j)^2)
  have poly : q =
    θ • ((1-(2:ℝ) • U+U^2) + (1-(2:ℝ) • V+V^2) +
      (2*θ) • (1-U-V+U*V) + (2*(1-θ)) • (T-U*T-V*T+U*(V*T))) -
      (1+θ-θ*a) • ((1+θ) • (1:ι→ι→ℝ) - (2*θ) • T - (1-θ) • (T^2)) := by
    funext i j
    simp [q,U,V,T,Pi.smul_apply,smul_eq_mul,two_smul]; ring
  change P q ≤ 0
  rw [poly]
  simp only [map_sub,map_smul,map_add,m1,mU,mV,mT,mUU,mVV,mUV,mUT,mVT,mTT,mUVT,smul_eq_mul]
  have az : a ≤ 1 := by
    simpa [a,z,hu,avg_const α h1] using mean_sq_bound hw h1 w
  have pos : 0 ≤ θ*(1-θ) := mul_nonneg hθ (sub_nonneg.mpr hθ')
  nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (sub_nonneg.mpr fa),
    mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr ba),mul_nonneg pos (sub_nonneg.mpr gb),
    mul_nonneg pos (mul_nonneg (sub_nonneg.mpr az) (sub_nonneg.mpr fa))]

/-- A contact distribution selects two actual unit normals. A zero contact
coefficient allows the two selected hyperplanes to be the same. -/
theorem select_pair [Nonempty ι] (α : ι→ℝ) (hw : ∀ i, 0≤α i) (h1 : ∑ i, α i=1)
    (n w : ι→E) (v : E) {h c : ℝ} (hc : h^2+c^2=1)
    (hn : ∀ i, ‖n i‖=1) (hu : ∀ i, ‖w i‖=1) (hv : ‖v‖≤1)
    (hv2 : ‖v‖^2=h^2+c^2*‖mean α w‖^2)
    (hnn : ∀ i j, ⟪n i,n j⟫=c^2+h^2*⟪w i,w j⟫)
    (hvn : ∀ i, ⟪v,n i⟫=h*c*(1-⟪mean α w,w i⟫)) :
    ∃ i j : ι, ∃ x y : E, ⟪x,n i⟫=0 ∧ ⟪y,n j⟫=0 ∧ v=x+y ∧ ‖x‖^2+‖y‖^2<1 := by
  classical
  by_cases hzero : ∃ i, ⟪v,n i⟫=0
  · obtain ⟨i,hi⟩ := hzero
    refine ⟨i,i,(2:ℝ)⁻¹ • v,(2:ℝ)⁻¹ • v,by simp [real_inner_smul_left,hi],
      by simp [real_inner_smul_left,hi],by module,?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) hv 2]
  let L := fun i j => numerator (‖v‖^2) ⟪n i,n j⟫ ⟪v,n i⟫ ⟪v,n j⟫
  have E0 : iid α L ≤ 0 := by
    let a := ‖mean α w‖^2
    let u := fun i => ⟪mean α w,w i⟫
    let t := fun i j => ⟪w i,w j⟫
    let θ := c^2
    let Q := fun i j => θ*((1-u i)^2+(1-u j)^2+2*(θ+(1-θ)*t i j)*(1-u i)*(1-u j))-
      (1+θ-θ*a)*(1+θ-2*θ*t i j-(1-θ)*(t i j)^2)
    have hQ : iid α Q ≤ 0 := avg_numerator hw h1 w hu (sq_nonneg c) (by dsimp [θ]; nlinarith [sq_nonneg h])
    have he (i j) : L i j = h^2 * Q i j := by
      change numerator (‖v‖^2) ⟪n i,n j⟫ ⟪v,n i⟫ ⟪v,n j⟫ = h^2*Q i j
      rw [numerator,hnn,hvn,hvn,hv2]
      change (h*c*(1-u i))^2+(h*c*(1-u j))^2+
        2*(c^2+h^2*t i j)*(h*c*(1-u i))*(h*c*(1-u j))-
        (2-(h^2+c^2*a))*(1-(c^2+h^2*t i j)^2) = _
      calc _ = h^2*c^2*((1-u i)^2+(1-u j)^2+2*(c^2+h^2*t i j)*(1-u i)*(1-u j))-
          (2-(h^2+c^2*a))*(1-(c^2+h^2*t i j)^2) := by ring
           _ = _ := by dsimp only [Q,θ]; rw [show h^2=1-c^2 by linarith]; ring
    change avg α (fun i => avg α (L i)) ≤ 0
    simp_rw [show ∀ i, L i = (fun j => h^2*Q i j) from fun i => funext (he i),avg_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hQ
  have existsneg : ∃ i j, L i j < 0 := by
    by_contra! allpos
    have Spos : ∃ i, 0 < α i := by
      by_contra! hm
      have h0 (i) : α i=0 := (hm i).antisymm (hw i)
      simp [h0] at h1
    obtain ⟨k,hk⟩ := Spos
    have lp : 0<L k k := by
      simp only [L,numerator,real_inner_self_eq_norm_sq,hn,one_pow,sub_self,mul_zero,sub_zero]
      nlinarith [sq_pos_of_ne_zero (fun h => hzero ⟨k,h⟩ : ⟪v,n k⟫≠0)]
    have inn (i) : 0 ≤ avg α (L i) := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (allpos i j)
    have ik : 0 < avg α (L k) := (mul_pos hk lp).trans_le
      (Finset.single_le_sum (f:=fun j => α j*L k j) (fun j _ => mul_nonneg (hw j) (allpos k j)) (Finset.mem_univ k))
    have ok := (mul_pos hk ik).trans_le
      (Finset.single_le_sum (f:=fun i => α i*avg α (L i)) (fun i _ => mul_nonneg (hw i) (inn i)) (Finset.mem_univ k))
    exact ok.not_ge E0
  obtain ⟨i,j,hij⟩ := existsneg
  exact ⟨i,j,pair_endpoints (hn i) (hn j) hij⟩

end Paper.HyperplaneEnergy
