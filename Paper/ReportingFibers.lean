import Paper.ReportingSpectrum

/-! Closed feasible-data set, compact extrema, and Borel fallback endpoints for
the varying scalar experiment in Appendix I. -/
noncomputable section
namespace Paper.Reporting
open ScalarPrice Set Target Filter
open scoped Topology RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] {n m : ℕ}

/-- Uniform bounds for the original ellipsoid around each positive definite parameter. -/
theorem ellipsoid_local_bound (W : X → Endom n) (R : X → ℝ) (cw : Continuous W)
    (cr : Continuous R) (hw : ∀ x, (W x).IsSymmetric)
    (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫) (hr : ∀ x, 0≤R x) (d : 0<n) :
    ∀ x : X, ∃ C : Set (Space n), IsCompact C ∧
      ∀ᶠ y in 𝓝 x, ∀ u : Space n, ⟪u,W y u⟫≤(R y)^2 → u∈C := by
  let k : Fin n := ⟨n-1,by omega⟩
  let e (x : X) := eigenvalue (W x) (hw x) k
  have ce : Continuous e := continuous_eigenvalue W cw hw k
  have pos x : 0<e x := by
    let b := (hw x).eigenvectorBasis finrank_euclideanSpace_fin
    have fr := canonical_frame (W x) (hw x)
    have h := pd x (b k) (fr.1.ne_zero k)
    rw [show (W x) (b k)=e x • b k from fr.2.2 k,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
    exact pos_of_mul_pos_left h (sq_nonneg _)
  let rad (x : X) := R x/Real.sqrt (e x)
  have rc : Continuous rad := cr.div (Real.continuous_sqrt.comp ce) (fun x => (Real.sqrt_pos.mpr (pos x)).ne')
  intro x
  refine ⟨Metric.closedBall 0 (rad x+1),isCompact_closedBall _ _,?_⟩
  filter_upwards [rc.continuousAt.eventually_lt_const (by linarith : rad x<rad x+1)] with y hy u hu
  have fr := canonical_frame (W y) (hw y)
  have lo : e y * ‖u‖^2 ≤ ⟪u,W y u⟫ := by
    rw [← frame_parseval fr.1,frame_rayleigh fr,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact fr.2.1 (show i≤k by change i.val≤n-1; omega)
  have hnorm : ‖u‖≤rad y := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (pos y))).mpr
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (hr y)).mp
    rw [mul_pow,Real.sq_sqrt (pos y).le,mul_comm]; exact lo.trans hu
  simpa only [Metric.mem_closedBall,dist_zero_right] using hnorm.trans hy.le

/-- Upper endpoint with the manuscript's finite sentinel on empty fibers. -/
theorem measurable_maximum_fallback [MeasurableSpace X] [BorelSpace X]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] (G : Set (X×Y)) (closed : IsClosed G)
    (bounds : ∀ x : X, ∃ C : Set Y, IsCompact C ∧ ∀ᶠ y in 𝓝 x, ∀ z, (y,z)∈G → z∈C)
    (f : X×Y → ℝ) (cf : Continuous f) (fallback : X → ℝ) (mf : Measurable fallback) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, (∃ y, (x,y)∈G) →
      IsGreatest ((fun y => f (x,y)) '' {y | (x,y)∈G}) (h x)) ∧
      ∀ x, (¬∃ y, (x,y)∈G) → h x=fallback x := by
  classical
  let D := {x | ∃ y, (x,y)∈G}
  have cd : IsClosed D := closed_feasible G closed bounds
  let v (x : X) := sSup ((fun y => f (x,y)) '' {y | (x,y)∈G})
  have att (x : X) (hx : x∈D) : IsGreatest ((fun y => f (x,y)) '' {y | (x,y)∈G}) (v x) := by
    obtain ⟨C,cp,near⟩ := bounds x
    have cs : IsClosed {y : Y | (x,y)∈G} := closed.preimage (continuous_const.prodMk continuous_id)
    have compact : IsCompact {y | (x,y)∈G} := cp.of_isClosed_subset cs near.self_of_nhds
    have cf' : Continuous (fun y => f (x,y)) := cf.comp (continuous_const.prodMk continuous_id)
    have im := compact.image cf'
    exact im.isGreatest_sSup (Nonempty.image _ hx)
  let h (x : X) := if x∈D then v x else fallback x
  refine ⟨h,?_,fun x hx => by simpa [h,hx,show x∈D from hx] using att x hx,
    fun x hx => if_neg (show x∉D from hx)⟩
  apply measurable_of_Ici
  intro a
  let H := G ∩ f ⁻¹' Ici a
  have cp := closed_feasible H (closed.inter (isClosed_Ici.preimage cf)) (by
    intro x; obtain ⟨C,cp,near⟩ := bounds x; refine ⟨C,cp,?_⟩
    filter_upwards [near] with y n z hz; exact n z hz.1)
  have eq : h ⁻¹' Ici a = {x | ∃ y, (x,y)∈H} ∪ (Dᶜ ∩ fallback ⁻¹' Ici a) := by
    ext x
    by_cases hx : x∈D
    · simp only [mem_preimage,mem_Ici,mem_union,mem_inter_iff,mem_compl_iff,hx,not_true_eq_false,false_and,or_false,h,if_pos]
      constructor
      · intro ha; obtain ⟨y,hy,he⟩ := (att x hx).1
        exact ⟨y,hy,show a≤f (x,y) from ha.trans he.ge⟩
      · rintro ⟨y,hy,ha⟩; exact ha.trans ((att x hx).2 ⟨y,hy,rfl⟩)
    · have empty : ¬∃ y, (x,y)∈H := fun ⟨y,h⟩ => hx ⟨y,h.1⟩
      simp [h,hx,empty]
  rw [eq]
  exact cp.measurableSet.union (cd.measurableSet.compl.inter (mf measurableSet_Ici))

theorem maximum_on_feasible_set {Y : Type*} [TopologicalSpace Y]
    (G : Set (X×Y)) (closed : IsClosed G)
    (bounds : ∀ x : X, ∃ C : Set Y, IsCompact C ∧ ∀ᶠ y in 𝓝 x, ∀ z, (y,z)∈G → z∈C)
    (f : X×Y → ℝ) (cf : Continuous f) (h : X → ℝ)
    (att : ∀ x, (∃ y, (x,y)∈G) → IsGreatest ((fun y => f (x,y)) '' {y | (x,y)∈G}) (h x)) :
    UpperSemicontinuousOn h {x | ∃ y, (x,y)∈G} := by
  apply (upperSemicontinuousOn_iff_isClosed_hypograph (closed_feasible G closed bounds)).mpr
  let H := {s : (X×ℝ)×Y | (s.1.1,s.2)∈G ∧ s.1.2≤f (s.1.1,s.2)}
  have proj : Continuous (fun s : (X×ℝ)×Y => (s.1.1,s.2)) := by fun_prop
  have ch : IsClosed H := (closed.preimage proj).inter (isClosed_le (continuous_snd.comp continuous_fst) (cf.comp proj))
  have c := closed_feasible H ch (by
    intro q; obtain ⟨C,cp,near⟩ := bounds q.1
    refine ⟨C,cp,?_⟩
    filter_upwards [(continuous_fst.tendsto q).eventually near] with s hs y hy
    exact hs y hy.1)
  convert c using 1
  ext q; constructor
  · rintro ⟨ex,hq⟩; obtain ⟨y,hy,he⟩ := (att q.1 ex).1
    exact ⟨y,hy,hq.trans he.ge⟩
  · rintro ⟨y,hy,hq⟩
    exact ⟨⟨y,hy⟩,hq.trans ((att _ ⟨y,hy⟩).2 ⟨y,hy,rfl⟩)⟩

/-- Feasibility and the reported upper scalar endpoint for all data and all
nonnegative noise levels, with the finite fallback on empty fibers. Apply also
to the negative functional for the lower endpoint. -/
theorem ellipsoid_scalar_endpoint [MeasurableSpace X] [BorelSpace X]
    (W : X → Endom n) (R ν : X → ℝ) (O : X → Space n →L[ℝ] Space m) (y : X → Space m)
    (ℓ : X → Space n →L[ℝ] ℝ) (fallback : X → ℝ)
    (cw : Continuous W) (cr : Continuous R) (cn : Continuous ν) (co : Continuous O)
    (cy : Continuous y) (cl : Continuous ℓ) (mf : Measurable fallback)
    (hw : ∀ x, (W x).IsSymmetric) (pd : ∀ x u, u≠0 → 0<⟪u,W x u⟫)
    (hr : ∀ x, 0≤R x) (d : 0<n) :
    let G := {q : X×Space n | ⟪q.2,W q.1 q.2⟫≤(R q.1)^2 ∧ ‖O q.1 q.2-y q.1‖≤ν q.1}
    let D := {x : X | ∃ u, (x,u)∈G}
    IsClosed D ∧ ∃ h : X → ℝ, Measurable h ∧ UpperSemicontinuousOn h D ∧
      (∀ x∈D, IsGreatest (ℓ x '' {u | (x,u)∈G}) (h x)) ∧ ∀ x∉D, h x=fallback x := by
  intro G D
  have closed : IsClosed G := by
    simp only [G,ofPred_and]
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have bounds (x : X) : ∃ C : Set (Space n), IsCompact C ∧ ∀ᶠ z in 𝓝 x, ∀ u, (z,u)∈G → u∈C := by
    obtain ⟨C,cp,near⟩ := ellipsoid_local_bound W R cw cr hw pd hr d x
    refine ⟨C,cp,?_⟩
    filter_upwards [near] with z hz u hu; exact hz u hu.1
  have cf : Continuous (fun q : X×Space n => ℓ q.1 q.2) := by fun_prop
  obtain ⟨h,mh,att,empty⟩ := measurable_maximum_fallback G closed bounds _ cf fallback mf
  exact ⟨closed_feasible G closed bounds,h,mh,maximum_on_feasible_set G closed bounds _ cf h att,att,empty⟩
end Paper.Reporting
