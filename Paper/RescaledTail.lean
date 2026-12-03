import Paper.DeepOuter
import Paper.LocalGraphFrame
import Paper.NestedNorm

/-! The image of the original covariance class under rescaling of only the deep
tail coordinates, as in Proposition 11.2. -/
noncomputable section
namespace Paper.RescaledTail
open ScalarPrice JointOuter ExactLifts DeepOuter Set PaperGeometry
open scoped Pointwise
variable {n r s t : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem row_scale (D : Mat t r) (g : Vec t) {z : Vec t} (hz : z∈schurBody D) :
    (fun j => g j*z j)∈schurBody (fun (j : Fin t) (i : Fin r) => g j*D j i) := by
  let D' : Mat t r := fun j i => g j*D j i
  change _ ∈ schurBody D'
  rw [schurBody_eq_factors D']
  rw [schurBody_eq_factors D] at hz
  obtain ⟨Y,c,hY,hc,he⟩ := hz
  refine ⟨Y,c,hY,hc,fun j => ?_⟩
  change (∑ i, (g j*D j i)*Y j i*c i) = g j*z j
  rw [←he j,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

def rescale (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s)) (ι : Fin t ↪ Fin s)
    (g : Vec t) (δ M : ℝ) : Space n →L[ℝ] Vec t := LinearMap.toContinuousLinearMap
  { toFun := fun x j => g j/(δ*M)*(e x).snd (ι j)
    map_add' := fun x y => by ext j; simp [mul_add]
    map_smul' := fun c x => by ext j; simp [mul_left_comm] }

private theorem slope (h : Vec r) (l : Vec s) (X : Space r →L[ℝ] Space s)
    {τ θ g δ : ℝ} (high : ∀ i, τ≤h i) (gap : ∀ j, l j<θ → g≤τ-l j)
    (gp : 0<g) (zero : ∀ u j, θ≤l j → (X u) j=0)
    (res : ‖X.comp (coordDiag h)-(coordDiag l).comp X‖≤δ) : ‖X‖≤δ/g := by
  let l' := fun j => min (l j) (τ-g)
  have eq : (coordDiag l').comp X = (coordDiag l).comp X := by
    apply ContinuousLinearMap.ext; intro u; ext j
    change (coordDiag l' (X u)) j=(coordDiag l (X u)) j
    simp only [diagonal_coordinate]
    by_cases hj : l j<θ
    · rw [show l' j=l j from min_eq_left (by linarith [gap j hj])]
    · rw [zero _ _ (not_lt.mp hj)]; simp
  have hgap := LocalGraph.coordinate_gap h l' high (fun j => min_le_right (l j) (τ-g)) X
  change (τ-(τ-g))*‖X‖ ≤ ‖X.comp (coordDiag h)-(coordDiag l').comp X‖ at hgap
  rw [eq,sub_sub_cancel] at hgap
  exact (le_div_iff₀ gp).mpr ((mul_comm ..).le.trans (hgap.trans res))

theorem rescaled_tail_image (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0<δ) (hm : 0<M) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ)
    (m : Fin t) (small : ∀ j, a k-a (idx (.inr (ι m))) ≤ a k-a (idx (.inr (ι j)))) :
    let e := frameSplit hf.1 idx
    let g := fun j => a k-a (idx (.inr (ι j)))
    let α := fun i => a (idx (.inl i))-a k
    let B := Threshold.cauchy g α
    let Q := rescale e ι g δ M
    let ratio := δ/g m
    let scale := (Real.sqrt (1+ratio^2))⁻¹
    scale > 2/Real.sqrt 5 ∧ scale • schurBody B ⊆ Q '' covarianceClass A k δ M ∧
      Q '' covarianceClass A k δ M ⊆ (2:ℝ) • schurBody B := by
  intro e g α B Q ratio scale
  let h := fun i : Fin r => a (idx (.inl i))
  let l := fun j : Fin s => a (idx (.inr j))
  let θ := a k-2*δ
  let D : Mat t r := fun j i => (h i-l (ι j))⁻¹
  have high (i) : a k≤h i := hf.2.1 (hh i)
  have low (j) : l (ι j)<θ := (deep _).mp (mem_range_self j)
  have gp (j) : 2*δ<g j := by dsimp [g]; linarith [show a (idx (.inr (ι j)))<a k-2*δ from low j]
  have pos (j) : 0<g j := by linarith [gp j]
  have Bform (j i) : B j i=g j*D j i := by
    change g j/(g j+α i)=g j*(h i-l (ι j))⁻¹
    rw [div_eq_mul_inv,show g j+α i=h i-l (ι j) by dsimp [g,α,h,l]; ring]
  have Dform (j i) : (g j)⁻¹*B j i=D j i := by rw [Bform,inv_mul_cancel_left₀ (pos j).ne']
  have rp : 0<ratio := div_pos hd (pos m)
  have rh : ratio<1/2 := (div_lt_iff₀ (pos m)).mpr (by linarith [gp m])
  have root : 0<Real.sqrt (1+ratio^2) := Real.sqrt_pos.mpr (by positivity)
  have sp : 0<scale := inv_pos.mpr root
  have rs := Real.sq_sqrt (show 0≤1+ratio^2 by positivity)
  have exactScale : scale^2*(1+ratio^2)=1 := by
    dsimp [scale]; rw [inv_pow,rs,inv_mul_cancel₀ (by positivity)]
  refine ⟨?_,?_,?_⟩
  · apply (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5))).mpr
    change 2 < (Real.sqrt (1+ratio^2))⁻¹ * Real.sqrt 5
    rw [←div_eq_inv_mul,lt_div_iff₀ root]
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [mul_pow,rs,Real.sq_sqrt (by norm_num)]
    nlinarith [mul_pos (sub_pos.mpr rh) (add_pos rp (by norm_num : (0:ℝ)<1/2))]
  · rintro _ ⟨z,hz,rfl⟩
    let y := fun j => (g j)⁻¹*z j
    have hy : y∈schurBody D := by simpa only [y,Dform] using row_scale B (fun j => (g j)⁻¹) hz
    let w := Threshold.pad ι ((δ*M) • y)
    have hw : w∈factors (symbol h l θ) δ M := by
      apply (pure_rows ι (D:=symbol h l θ) (fun j hnot i => by simp [symbol,show ¬l j<θ from (deep j).not.mp hnot])
        (fun j hnot => Threshold.pad_out ι _ hnot) _ _).mpr
      have dll : (fun j i => symbol h l θ (ι j) i)=D := by funext j i; simp [symbol,low,D]
      have ww : w ∘ ι = (δ*M) • y := funext (Threshold.pad_in ι _)
      rw [dll,ww,←dilate_eq_factors D hd hm,←schurBody_eq_factors]
      exact Set.smul_mem_smul_set hy
    have hw' : w∈factors (symbol h l θ) (2*(δ/2)) M := by rwa [show 2*(δ/2)=δ by ring]
    obtain ⟨X,d,db,xb,xe,xzero⟩ := realize_tail h l θ (δ:=δ/2) (by positivity) hm.le
      (fun j hj i => hj.trans_le (by dsimp [θ]; linarith [high i])) hw'
    have residual : ‖X.comp (coordDiag h)-(coordDiag l).comp X‖≤δ := by linarith
    have hn : ‖X‖≤ratio := slope h l X high (fun j hj => by
      obtain ⟨q,rfl⟩ := (deep j).mpr hj; exact small q) (pos m) xzero residual
    let p := WithLp.toLp 2 (scale • d,X (scale • d))
    have normd : ‖p‖ ≤ M := by
      apply le_of_sq_le_sq _ hm.le
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖scale • d‖^2 + ‖X (scale • d)‖^2 ≤ M^2
      have bd := (X.le_opNorm d).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg d))
      simp only [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos sp,mul_pow]
      calc _ ≤ scale^2*M^2+scale^2*(ratio*M)^2 := by
              gcongr
              exact bd.trans (mul_le_mul_of_nonneg_left db rp.le)
           _ = M^2 := by linear_combination M^2*exactScale
    refine ⟨e.symm p,covariance_graph_ball hA k e _ _ (frameSplit_diagonal hf idx)
      (frameSplit_head_witness hA hf k idx high) X residual _ normd,?_⟩
    funext j
    change g j/(δ*M)*(e (e.symm p)).snd (ι j)=scale*z j
    rw [e.apply_symm_apply]; change _*(X (scale • d)) (ι j)=_
    rw [map_smul]; change _*(scale*(X d) (ι j))=_
    have co := congrFun xe (ι j); change (X d) (ι j)=w (ι j) at co
    rw [co,show w (ι j)=(δ*M)*y j from Threshold.pad_in ι _ j]
    dsimp [y]; field_simp [(pos j).ne']
  · rintro _ ⟨x,hx,rfl⟩
    have hx' := (body_geometry hA hf k idx hh ht hd.le hm).1 hx
    obtain ⟨_,z,hz,eq⟩ := (pure_body_coordinates e h l θ ι deep hd hm x).mp hx'
    have hz' : (fun j => g j*z j) ∈ schurBody B := by simpa only [←Bform] using row_scale D g hz
    refine ⟨_,hz',?_⟩
    funext j
    have he := congrFun eq j
    change (2*δ*M)*z j=(e x).snd (ι j) at he
    change 2*(g j*z j)=g j/(δ*M)*(e x).snd (ι j)
    rw [←he]; field_simp

end Paper.RescaledTail
