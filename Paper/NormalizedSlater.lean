import Paper.SpectralPrior

/-! The strictly feasible PSD blocks and reduced-kernel witness of the normalized moment lift. -/
noncomputable section
namespace Paper.Moment
open Set ScalarPrice ExactLifts SpectralRecovery Filter Matrix Real Target
open scoped Topology Pointwise RealInnerProductSpace
variable {n s r m d : ℕ}

def strictBlocks (D : Mat s r) (z : Vec s) (u : Vec r) (Q : Fin s → Mat r r) : Prop :=
  (∀ i,0<u i) ∧ ∑ i,u i<1 ∧ (∀ j,(Q j).PosDef) ∧
  (diagonal u-∑ j,Q j).PosDef ∧ ∀ j,z j<quad (Q j) (D j)

private theorem small_linear {z c : ℝ} (hz : 0<z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t*c<z := by
  have ct : Continuous (fun t : ℝ => t*c) := continuous_id.mul continuous_const
  exact (ct.continuousAt.tendsto.eventually_lt_const (by simpa using hz)).filter_mono nhdsWithin_le_nhds

theorem normalized_strict (D : Mat s r) (row : ∀ j,D j≠0)
    (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] Space m) {M ε : ℝ} (hM : 0<M) :
    ∃ (t : ℝ) (u : Vec r) (Q : Fin s → Mat r r), 0<t ∧
      let V := t • ContinuousLinearMap.id ℝ (Space n)
      V.IsPositive ∧ (∀ x : Space n,x≠0 → 0<⟪x,V x⟫) ∧
      traceVal V < M^2 ∧ (0<ε → gramTrace O V < ε^2) ∧ strictBlocks D (squareMoment J V) u Q := by
  let I := ContinuousLinearMap.id ℝ (Space n)
  let U : ℝ := 1/((r:ℝ)+1)
  let e := U/((s:ℝ)+1)
  let u : Vec r := fun _=>U
  let Q : Fin s → Mat r r := fun _ => diagonal (fun _=>e)
  have Up : 0<U := by dsimp [U]; positivity
  have ep : 0<e := by dsimp [e]; positivity
  have qu j : (Q j).PosDef := Matrix.posDef_diagonal_iff.mpr (fun _=>ep)
  have slack : diagonal u-∑ j,Q j=diagonal (fun _=>U-s*e) := by
    ext i k; by_cases h : i=k
    · subst k; simp [Q,u,Matrix.diagonal]
    · simp [Q,u,Matrix.diagonal,h]
  have se : 0<U-s*e := by
    have p : 0<(s:ℝ)+1 := by positivity
    have eq := (div_mul_cancel₀ U p.ne')
    change e*((s:ℝ)+1)=U at eq
    nlinarith
  have qpos j : 0<quad (Q j) (D j) := by
    simpa [quad] using (qu j).dotProduct_mulVec_pos (row j)
  have smallJ : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j,t*squareMoment J I j<quad (Q j) (D j) :=
    Filter.eventually_all.mpr (fun j => small_linear (qpos j))
  have smallO : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<ε → t*gramTrace O I<ε^2 := by
    by_cases h : 0<ε
    · exact (small_linear (sq_pos_of_pos h)).mono fun _ g _=>g
    · filter_upwards with t z; exact (h z).elim
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,⟨j,o⟩,h,m⟩ := ((smallJ.and smallO).and (positive.and (small_linear (c:=traceVal I) (sq_pos_of_pos hM)))).exists
  refine ⟨t,u,Q,h,(ContinuousLinearMap.isPositive_id.smul_of_nonneg h.le),?_,?_,?_,fun _=>Up,?_,qu,?_,?_⟩
  · intro x hx
    change 0<⟪x,t • x⟫
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_pos h (sq_pos_of_pos (norm_pos_iff.mpr hx))
  · simpa [I] using m
  · intro he; simpa [I] using o he
  · simp [u,U]; exact (div_lt_one (by positivity : 0<(r:ℝ)+1)).mpr (by linarith)
  · rw [slack]; exact Matrix.posDef_diagonal_iff.mpr (fun _=>se)
  · intro j'; simpa [I] using j j'

private theorem member_of_blocks (D : Mat s r) {z : Vec s} (nz : ∀ i,0≤z i)
    {u : Vec r} {Q : Fin s → Mat r r} (h : strictBlocks D z u Q) :
    z∈coordinateSquares (schurPrior D) := by
  let x : Space s := WithLp.toLp 2 (fun j=>√(z j))
  refine ⟨x,?_,funext (fun j=>Real.sq_sqrt (nz j))⟩
  change x.ofLp∈schurBody D
  rw [schurBody_eq_factors,factors_iff_rowLift,rowLift_iff_squareLift]
  refine ⟨u,fun i=>(h.1 i).le,by simpa using h.2.1.le,Q,fun j=>(h.2.2.1 j).posSemidef,by simpa using h.2.2.2.1.posSemidef,?_⟩
  intro j
  change √(z j)^2≤_; rw [Real.sq_sqrt (nz j)]; exact (h.2.2.2.2 j).le

/-- Strict feasibility for the actual positive-noise square-moment program. -/
theorem positive_noise_slater (D : Mat s r) (row : ∀ j,D j≠0)
    (J : Space n →L[ℝ] Space s) (O : Space n →L[ℝ] Space m) {M ε : ℝ} (hm : 0<M) (he : 0<ε) :
    ∃ (t : ℝ) (u : Vec r) (Q : Fin s → Mat r r), 0<t ∧
      let V := t • ContinuousLinearMap.id ℝ (Space n)
      V∈primalSet J O (coordinateSquares (schurPrior D)) M ε ∧ (∀ x,x≠0 → 0<⟪x,V x⟫) ∧
      traceVal V<M^2 ∧ gramTrace O V<ε^2 ∧ strictBlocks D (squareMoment J V) u Q := by
  obtain ⟨t,u,Q,h,hp,hpd,tr,ob,bl⟩ := normalized_strict D row J O (ε:=ε) hm
  exact ⟨t,u,Q,h,⟨hp,tr.le,(ob he).le,member_of_blocks D (squareMoment_nonneg J hp) bl⟩,hpd,tr,ob he,bl⟩

/-- Strict feasibility on the kernel coordinates of the zero-noise reduced program. -/
theorem zero_noise_slater (D : Mat s r) (row : ∀ j,D j≠0) (N : Space d →ₗᵢ[ℝ] Space n)
    (J : Space n →L[ℝ] Space s) {M : ℝ} (hm : 0<M) :
    ∃ (t : ℝ) (u : Vec r) (Q : Fin s → Mat r r), 0<t ∧
      let V := t • ContinuousLinearMap.id ℝ (Space d)
      V∈reducedSet N J (coordinateSquares (schurPrior D)) M ∧ (∀ x,x≠0 → 0<⟪x,V x⟫) ∧
      traceVal V<M^2 ∧ strictBlocks D (squareMoment (J.comp N.toContinuousLinearMap) V) u Q := by
  obtain ⟨t,u,Q,h,hp,hpd,tr,_,bl⟩ := normalized_strict D row (J.comp N.toContinuousLinearMap) (0 : Endom d) (ε:=0) hm
  exact ⟨t,u,Q,h,⟨hp,tr.le,member_of_blocks D (squareMoment_nonneg _ hp) bl⟩,hpd,tr,bl⟩
end Paper.Moment
