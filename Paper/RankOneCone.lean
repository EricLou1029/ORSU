import Paper.RankOneHull

/-! Sharp planar cone in every separated simple-top rank-one covariance model. -/
noncomputable section
namespace Paper
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {A : Endom (n+1)}
variable {v : Fin (n+1) → Space (n+1)} {a : Fin (n+1) → ℝ}
variable {δ g M c d : ℝ}

/-- The acute cap has sine d and cosine c, with g c d = δ. -/
theorem rankOne_cap_constants (hδ : 0 < δ) (hg : 2*δ < g) :
    ∃ c d : ℝ, 0 < d ∧ d < c ∧ c^2 + d^2 = 1 ∧ g*c*d = δ := by
  let f := fun t : ℝ => g^2*t*(1-t)
  have h0 : f 0 < δ^2 := by dsimp [f]; nlinarith
  have h1 : δ^2 < f (1/2) := by dsimp [f]; nlinarith [mul_pos (sub_pos.mpr hg) (by linarith : 0<g+2*δ)]
  obtain ⟨p,hp,hval⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
    (f:=f) (by dsimp [f]; fun_prop) (show δ^2 ∈ Icc (f 0) (f (1/2)) from ⟨h0.le,h1.le⟩)
  have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun e => h0.ne (e ▸ hval))
  have hp1 : p < 1/2 := lt_of_le_of_ne hp.2 (fun e => h1.ne (e ▸ hval.symm))
  let c := Real.sqrt (1-p)
  let d := Real.sqrt p
  have hc : c^2=1-p := Real.sq_sqrt (by linarith)
  have hd : d^2=p := Real.sq_sqrt hp0.le
  have dc : d < c := by
    dsimp [c,d]; exact Real.sqrt_lt_sqrt hp0.le (by linarith)
  have d0 : 0 < d := Real.sqrt_pos.mpr hp0
  refine ⟨c,d,d0,dc,by linarith,?_⟩
  have he : (g*c*d)^2 = δ^2 := by
    rw [mul_pow,mul_pow,hc,hd]; dsimp [f] at hval; linarith
  nlinarith [mul_pos (mul_pos (by linarith : 0<g) (d0.trans dc)) d0]

private theorem tail_coords_simple (hδ : 0 < δ) (hg : 2*δ < g)
    (hgap : ∀ i, i ≠ 0 → g ≤ a 0-a i) {u : Space (n+1)} (i : Fin (n+1)) :
    tailCoords v a u i = if i = 0 then 0 else ⟪v i,u⟫ := by
  by_cases hi : i = 0
  · simp [tailCoords,hi]
  · have h : a i ≠ a 0 := by intro eq; linarith [hgap i hi]
    simp [tailCoords,h,hi]

private theorem gap_cases (hgap : ∀ i, i ≠ 0 → g ≤ a 0-a i) (i : Fin (n+1)) :
    a i = a 0 ∨ g ≤ a 0 - a i := by
  by_cases hi : i=0
  · simp [hi]
  · exact Or.inr (hgap i hi)

private theorem cone_unit (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, i ≠ 0 → g ≤ a 0-a i)
    (hd : 0<d) (hdc : d<c) (hcs : c^2+d^2=1) (hcd : g*c*d=δ)
    {j : Fin (n+1)} (hj : j≠0) {u : Space (n+1)} (hu : ‖u‖=1)
    (hk : u ∈ covarianceClass A 0 δ 1) : c*|⟪v j,u⟫| ≤ d*|⟪v 0,u⟫| := by
  let z := tailCoords v a u
  let G := tailGap a g
  have ge (i) : g ≤ G i := by
    by_cases h : a i = a 0
    · simp [G,tailGap,h]
    · simpa [G,tailGap,h] using (gap_cases hgap i).resolve_left h
  have mem := (rankOne_sphere_iff_tail hA hf hδ hg (gap_cases hgap) hu).mp hk
  obtain ⟨t,ht,hs⟩ := (ellipticTail_iff hδ.le (fun i => hg.trans_le (ge i))).mp mem
  let p := ∑ i, (z i)^2
  have c0 := hd.trans hdc
  have g0 : 0 < g := by linarith
  have low : p*(g*(g-2*t)) ≤ δ^2-t^2 := by
    apply le_trans _ hs
    dsimp [p]; rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_mul (ge i) (by linarith [ge i]) (by linarith [ht.2]) (g0.le.trans (ge i))
  have dp : δ^2 = g^2*d^2*(1-d^2) := by
    rw [←hcd,mul_pow,mul_pow,←show c^2 = 1-d^2 by linarith]; ring
  have cap : p ≤ d^2 := by
    apply le_of_mul_le_mul_right (a:=g*(g-2*t)) _ (mul_pos g0 (by linarith [ht.2]))
    rw [dp] at low
    nlinarith [sq_nonneg (t-g*d^2)]
  have split : p + ⟪v 0,u⟫^2 = 1 := by
    have sums : (∑ i, ((z i)^2 + (if i=0 then ⟪v i,u⟫^2 else 0))) = ∑ i, ⟪v i,u⟫^2 := by
      apply Finset.sum_congr rfl; intro i _
      change (tailCoords v a u i)^2 + _ = _
      rw [tail_coords_simple hδ hg hgap]
      split <;> simp_all
    simpa [Finset.sum_add_distrib,z,p,frame_parseval hf.1 u,hu] using sums
  have one : ⟪v j,u⟫^2 ≤ p := by
    calc _ = (z j)^2 := by simp [z,tail_coords_simple hδ hg hgap,hj]
         _ ≤ _ := Finset.single_le_sum (f:=fun i => (z i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  apply le_of_sq_le_sq _ (mul_nonneg hd.le (abs_nonneg _))
  rw [mul_pow,mul_pow,sq_abs,sq_abs]
  calc c^2*⟪v j,u⟫^2 ≤ c^2*d^2 := mul_le_mul_of_nonneg_left (one.trans cap) (sq_nonneg _)
       _ ≤ d^2*⟪v 0,u⟫^2 := by nlinarith [mul_nonneg (sq_nonneg d) (by linarith : 0 ≤ ⟪v 0,u⟫^2-c^2)]

/-- The double-cone constraint for every state, including zero and submaximal amplitude. -/
theorem rankOne_cone_bound (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, i ≠ 0 → g ≤ a 0-a i)
    (hd : 0<d) (hdc : d<c) (hcs : c^2+d^2=1) (hcd : g*c*d=δ)
    {j : Fin (n+1)} (hj : j≠0) {x : Space (n+1)} (hk : x ∈ covarianceClass A 0 δ M) :
    c*|⟪v j,x⟫| ≤ d*|⟪v 0,x⟫| := by
  by_cases hx : x=0
  · simp [hx]
  have hpos := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖=1 := by
    dsimp only [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne']
  have he := cone_unit hA hf hδ hg hgap hd hdc hcs hcd hj hu (covarianceClass_rescale hk hu.le)
  dsimp [u] at he
  rw [real_inner_smul_right,real_inner_smul_right,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hpos),
    ←mul_assoc,mul_comm c, mul_assoc,←mul_assoc d, mul_comm d, mul_assoc] at he
  exact le_of_mul_le_mul_left he (inv_pos.mpr hpos)

/-- At the least positive spectral gap, both corners of the sharp planar
sector occur as states of the original covariance model. -/
theorem rankOne_cap_endpoint (hA : A.IsPositive) (hf : OrderedFrame A v a)
    (hδ : 0 < δ) (hg : 2*δ < g) (hgap : ∀ i, i ≠ 0 → g ≤ a 0-a i)
    (hd : 0<d) (hdc : d<c) (hcs : c^2+d^2=1) (hcd : g*c*d=δ)
    {j : Fin (n+1)} (hj : j≠0) (hgj : a 0-a j=g) (hM : 0<M)
    {s : ℝ} (hs : s^2 = c^2) :
    M • (s • v 0+d • v j) ∈ covarianceClass A 0 δ M := by
  let u := s • v 0+d • v j
  have e0j : ⟪v 0,v j⟫ = 0 := by rw [orthonormal_iff_ite.mp hf.1,if_neg hj.symm]
  have hu : ‖u‖ = 1 := by
    have h : ‖u‖^2=1 := by
      simp only [u,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,e0j,mul_zero,
        add_zero,norm_smul,Real.norm_eq_abs,hf.1.norm_eq_one,mul_one,sq_abs,hs,hcs]
    nlinarith [norm_nonneg u]
  have g0 : 0<g := by linarith
  have aj : a j≠a 0 := by intro h; linarith
  have z (i) : tailCoords v a u i = if i=j then d else 0 := by
    rw [tail_coords_simple hδ hg hgap]
    by_cases hi : i=0
    · simp [hi,hj.symm]
    · simp [u,hi,inner_add_right,real_inner_smul_right,orthonormal_iff_ite.mp hf.1]
  have hk : u ∈ covarianceClass A 0 δ 1 := by
    apply (rankOne_sphere_iff_tail hA hf hδ hg (gap_cases hgap) hu).mpr
    have ge (i) : 2*δ < tailGap a g i := by
      by_cases hi : a i=a 0
      · simpa [tailGap,hi] using hg
      · simpa [tailGap,hi] using hg.trans_le ((gap_cases hgap i).resolve_left hi)
    apply (ellipticTail_iff hδ.le ge).mpr
    refine ⟨g*d^2,⟨mul_nonneg g0.le (sq_nonneg _),?_⟩,?_⟩
    · rw [←hcd]; nlinarith [mul_pos (mul_pos g0 hd) (sub_pos.mpr hdc)]
    · rw [Finset.sum_eq_single j (by intro i _ hij; simp [z,hij]) (by simp)]
      simp [z,tailGap,aj,hgj]
      rw [←hcd,mul_pow,mul_pow,show c^2 = 1-d^2 by linarith]
      apply le_of_eq; ring
  apply covarianceClass_rescale hk
  simp [norm_smul,Real.norm_eq_abs,abs_of_pos hM,hu]

end Paper
