import Paper.JointMomentRecovery
import Paper.EllipsoidInner

/-! The optimal moment decoder for the concrete joint semidefinite body in Appendix F. -/
noncomputable section
namespace Paper.JointMoment
open Set Real ScalarPrice GaussianClip Moment ExactLifts SpectralRecovery MeasureTheory ProbabilityTheory
  Target JointOuter DeepOuter OuterNesting PaperGeometry
open scoped Pointwise RealInnerProductSpace
variable {n R S r s t m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem joint_moment_decoder (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (I : Fin R ⊕ Fin S ≃ Fin n) (J : Fin r ⊕ Fin s ≃ Fin n)
    (bigHead : ∀ i,a k≤a (I (.inl i))) (bigTail : ∀ j,a (I (.inr j))<a k)
    (head : ∀ i,J (.inl i)≤k) (tail : ∀ j,k<J (.inr j))
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (he : 0<ε) (ι : Fin t ↪ Fin s)
    (deep : ∀ j,j∈range ι ↔ a (J (.inr j))<a k-2*δ) (j₀ : Fin t)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let E := (frameBasis hf.1).repr
    let C := E.symm ⁻¹' jointBody hf.1 I a δ M
    let B := Threshold.cauchy (fun j => a k-a (J (.inr (ι j)))) (fun i => a (J (.inl i))-a k)
    let K := covarianceClass A k δ M
    ∃ L : Space m →L[ℝ] Space p, optimalDecoder E.toContinuousLinearEquiv.toContinuousLinearMap O T C M ε L ∧
      VectorRisk.bounds K O T ε L (jointMultiplier ‖Threshold.schurMultiplier B‖*VectorRisk.risk K O T (ε/3)) := by
  intro E C B K
  let C₀ := jointBody hf.1 I a δ M
  let D := deepBody hf.1 J a k δ M
  let g := fun j => a k-a (J (.inr (ι j)))
  let α := fun i => a (J (.inl i))-a k
  let e := frameSplit hf.1 J
  let F := features e ι g δ M
  let F' := F.comp E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun j => J (.inr (ι j))
  let d := fun j => (2:ℝ)⁻¹*(g j/(δ*M))
  have ec (x : Space n) (i) : E x i=⟪v i,x⟫ := by
    rw [←frameBasis_apply hf.1]; exact OrthonormalBasis.repr_apply_apply ..
  have es (x : Space n) (i) : ⟪v i,E.symm x⟫=x i := by rw [←ec,E.apply_symm_apply]
  have gp (j) : 0<g j := by dsimp [g]; linarith [(deep (ι j)).mp (mem_range_self j)]
  have dpos (j) : 0≤d j := by dsimp [d]; positivity [gp j]
  have coord (x : Space n) (j) : (F' x) j=d j*x (f j) := by
    change 2⁻¹*(g j/(δ*M)*((frameSplit hf.1 J (E.symm x)).snd (ι j)))=(2⁻¹*(g j/(δ*M)))*x (f j)
    rw [tail_coordinate,es]; ring
  have form : D={x : Space n | ‖x‖≤M ∧ F x∈schurPrior B} := body_features hf k J head hd hm ι deep
  obtain ⟨cd,dh,hc'⟩ := joint_nesting hA hf k I J bigHead bigTail head tail hd.le hm.le
  have cd' : C ⊆ {x : Space n | ‖x‖≤M ∧ F' x∈schurPrior B} := by
    intro x hx
    have p : E.symm x∈D := cd hx
    rw [form] at p
    exact ⟨by simpa using p.1,p.2⟩
  have dc' : {x : Space n | ‖x‖≤M ∧ F' x∈schurPrior B} ⊆ (3:ℝ) • C := by
    rintro x ⟨xn,xf⟩
    have p : E.symm x∈D := by rw [form]; exact ⟨by simpa using xn,xf⟩
    obtain ⟨y,hy,ey⟩ := hc' (dh p)
    refine ⟨E y,show E.symm (E y)∈C₀ by simpa,?_⟩
    change (3:ℝ) • y=E.symm x at ey
    simpa only [map_smul,E.apply_symm_apply] using congrArg E ey
  obtain ⟨cp,cv⟩ := opBody_compact_convex (frameSplit hf.1 I) (fun i => a (I (.inl i))) (fun j => a (I (.inr j))) hd.le hm.le
  have cc : Convex ℝ C := cv.linear_preimage E.symm.toLinearMap
  have compact : IsCompact C := E.symm.toHomeomorph.isCompact_preimage.mpr cp
  have sb := opBody_nominal_solid hf.1 I (fun i=>a (I (.inl i))) (fun j=>a (I (.inr j))) hd.le hm.le
  have sol (x : Space n) (hx : x∈C) (y : Space n) (h : ∀ i,|y i|≤|x i|) : y∈C :=
    sb _ hx _ (fun i => by simpa only [es] using h i)
  have sq : coordinateSquares C=nominalSquares v '' C₀ := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E.symm x,hx,funext (fun i => by simp [nominalSquares,es])⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨E x,show E.symm (E x)∈C₀ by simpa,funext (fun i => ?_)⟩
      simp [nominalSquares,ec]
  have sc : Convex ℝ (coordinateSquares C) := sq ▸ opBody_nominal_square_convex hf.1 I
    (fun i=>a (I (.inl i))) (fun j=>a (I (.inr j))) hd.le hm.le
  obtain ⟨inc,inner⟩ := frameSplit_sandwich hA hf k I bigHead bigTail (δ:=δ) (M:=M)
  have middle : halfDiff K ⊆ C₀ := (halfDiff_subset_hull (fun _ hx => covarianceClass_neg hx)).trans (convexHull_min inc cv)
  obtain ⟨b,bp,ball⟩ := covariance_halfDiff_ball hA hf k hd hm
  have c0 : C∈nhds 0 := by
    apply Filter.mem_of_superset (Metric.closedBall_mem_nhds (0:Space n) bp)
    intro x hx; apply middle; apply ball
    simpa [Metric.mem_closedBall] using hx
  obtain ⟨i₀,zero⟩ : ∃ i, α i=0 := by
    obtain ⟨z,hz⟩ := J.surjective k
    rcases z with i|j
    · exact ⟨i,by simp [α,hz]⟩
    · exact False.elim ((ne_of_lt (tail j)) hz.symm)
  have outer (x : Space n) (hx : x∈K) : ‖x‖≤M ∧ E x∈C :=
    ⟨hx.1,show E.symm (E x)∈C₀ by simpa [C₀,jointBody] using inc hx⟩
  have inside : E ⁻¹' C ⊆ (3:ℝ) • halfDiff K := by
    intro x hx
    apply (mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (3:ℝ)≠0) _ _).mpr
    exact inner x (by simpa [C,jointBody] using hx)
  apply decoder_of_joint_gauge E O T compact cc c0 sol sc covarianceClass_compact
    ⟨0,zero_mem_covarianceClass hA hd.le hm.le⟩ hm he outer inside
  intro μ _ center st
  exact joint_gaussian C cc c0 sol g α gp (fun i => sub_nonneg.mpr (hf.2.1 (head i)))
    j₀ i₀ zero f d dpos F' coord hm cd' dc' μ center st
end Paper.JointMoment
