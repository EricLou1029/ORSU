import Paper.TargetSelection

/-! Sampling the noise pencil and counting attainable target dimensions, Section 3. -/
noncomputable section
namespace Paper.Target
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The mesh condition brackets every parameter by two adjacent sample values at distance at most h. -/
theorem grid_error (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (R ε : ℝ) (k : Fin n) (G : Finset ℝ) (inside : ∀ t∈G, t∈Icc (0:ℝ) 1) {h : ℝ}
    (mesh : ∀ t∈Icc (0:ℝ) 1, ∃ u∈G, ∃ z∈G, u≤t ∧ t≤z ∧ z-u≤h) :
    let f := pencilEigenvalue W O hW R ε k
    let L := ‖(R^2)⁻¹ • W - (ε^2)⁻¹ • O.adjoint.comp O‖
    ∃ t∈Icc (0:ℝ) 1, ∃ u∈G, IsMaxOn f (Icc 0 1) t ∧ IsMaxOn f (G:Set ℝ) u ∧
      0≤f t-f u ∧ f t-f u≤h*L/2 := by
  intro f L
  obtain ⟨t,ht,max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (pencilEigenvalue_continuous W O hW R ε k).continuousOn
  obtain ⟨a,ha,z,hz,at',tz,mesh'⟩ := mesh t ht
  obtain ⟨u,hu,umax⟩ := Finset.exists_max_image G f ⟨a,ha⟩
  obtain ⟨v,hv,near⟩ : ∃ v∈G,|t-v|≤h/2 := by
    by_cases c : t-a≤h/2
    · exact ⟨a,ha,by rwa [abs_of_nonneg (sub_nonneg.mpr at')]⟩
    · exact ⟨z,hz,by rw [abs_of_nonpos (sub_nonpos.mpr tz)]; linarith⟩
  have bound := (pencilEigenvalue_lipschitz W O hW R ε k).dist_le_mul t v
  change |f t-f v|≤L*|t-v| at bound
  have l : 0≤L := norm_nonneg _
  exact ⟨t,ht,u,hu,max,fun x hx => umax x hx,sub_nonneg.mpr (max (inside u hu)),by
    linarith [le_abs_self (f t-f v),umax v hv,mul_le_mul_of_nonneg_left near l]⟩

def eigenCount (f : Fin n → ℝ) (τ : ℝ) : ℕ := (Finset.univ.filter (fun i => τ≤f i)).card

theorem eigenCount_le_iff (f : Fin n → ℝ) (ha : Antitone f) (k : Fin n) (τ : ℝ) :
    k.val+1≤eigenCount f τ ↔ τ≤f k := by
  classical
  constructor
  · intro h
    by_contra! bad
    have sub : (Finset.univ.filter (fun i => τ≤f i)) ⊆ Finset.Iio k := by
      intro i hi
      apply Finset.mem_Iio.mpr; by_contra! hk
      exact (bad.not_ge ((Finset.mem_filter.mp hi).2.trans (ha hk)))
    have lim := Finset.card_le_card sub
    rw [Fin.card_Iio] at lim
    unfold eigenCount at h; omega
  · intro hk
    rw [←Fin.card_Iic k]
    apply Finset.card_le_card
    intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.trans (ha (Finset.mem_Iic.mp hi))⟩

variable [MeasurableSpace F] [BorelSpace F]
def feasibleDimensions (K : Set (Space n)) (O : Space n →L[ℝ] F) (ε τ : ℝ) : Set ℕ :=
  {d | d=0 ∨ ∃ k : Fin n, d=k.val+1 ∧ ∃ U : Space (k.val+1) →ₗᵢ[ℝ] Space n,
    VectorRisk.risk K O U.toContinuousLinearMap.adjoint ε ≤ τ}

theorem threshold_dimension (W : Endom n) (O : Space n →L[ℝ] F) (hW : W.IsPositive)
    (hp : ∀ x : Space n, x≠0 → 0<⟪x,W x⟫) {R ε τ : ℝ} (hr : 0<R) (he : 0<ε) (ht : 0<τ) :
    let K := {z : Space n | ⟪z,W z⟫≤R^2}
    let count := fun θ => eigenCount (fun i => pencilEigenvalue W O hW R ε i θ) (τ^2)⁻¹
    ∃ θ∈Icc (0:ℝ) 1, IsMaxOn count (Icc 0 1) θ ∧ IsGreatest (feasibleDimensions K O ε τ) (count θ) := by
  intro K count
  have cc (k : Fin n) (z : ℝ) : k.val+1≤count z ↔ (τ^2)⁻¹≤pencilEigenvalue W O hW R ε k z :=
    eigenCount_le_iff _ (canonical_frame _ (pencil_symmetric W O hW R ε z)).2.1 k _
  have iff (k : Fin n) : (∃ U : Space (k.val+1) →ₗᵢ[ℝ] Space n, VectorRisk.risk K O U.toContinuousLinearMap.adjoint ε≤τ)
      ↔ ∃ θ∈Icc (0:ℝ) 1, k.val+1 ≤ count θ := by
    obtain ⟨t,tm,ma,pos⟩ := pencil_maximum W O hW hp hr ε k
    obtain ⟨_,eq,least⟩ := selection_positive W O hW hp hr he k tm ma
       (canonical_frame _ (pencil_symmetric W O hW R ε t))
    constructor
    · rintro ⟨U,h⟩
      have rn : 0≤VectorRisk.risk K O U.toContinuousLinearMap.adjoint ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
      have p := (least.2 ⟨U,rfl⟩).trans ((sq_le_sq₀ rn ht.le).mpr h)
      exact ⟨t,tm,(cc k t).mpr (by simpa [pos.ne',(sq_pos_of_pos ht).ne'] using
        (inv_le_inv₀ (sq_pos_of_pos ht) (inv_pos.mpr pos)).mpr p)⟩
    · rintro ⟨u,hu,h⟩
      have lo := ((cc k u).mp h).trans (ma hu)
      have sq := (inv_le_inv₀ pos (inv_pos.mpr (sq_pos_of_pos ht))).mpr lo
      rw [inv_inv] at sq
      exact ⟨_,le_of_sq_le_sq (eq.trans_le sq) ht.le⟩
  have non : (count '' Icc (0:ℝ) 1).Nonempty := ⟨_,0,left_mem_Icc.mpr zero_le_one,rfl⟩
  have ub : ∀ z, count z≤n := fun z => (Finset.card_filter_le _ _).trans_eq (by simp)
  obtain ⟨_,⟨⟨θ,hθ,rfl⟩,max⟩⟩ := (show BddAbove (count '' Icc (0:ℝ) 1) from
    ⟨n,fun _ ⟨z,_,e⟩ => e ▸ ub z⟩).exists_isGreatest_of_nonempty non
  have m (u) (hu : u∈Icc (0:ℝ) 1) : count u≤count θ := max ⟨u,hu,rfl⟩
  refine ⟨θ,hθ,fun u hu => m u hu,?_,?_⟩
  · by_cases h : count θ=0
    · exact .inl h
    · let k : Fin n := ⟨count θ-1,by have := ub θ; omega⟩
      have eq : count θ=k.val+1 := by dsimp [k]; omega
      exact .inr ⟨k,eq,(iff k).mpr ⟨θ,hθ,eq.ge⟩⟩
  · rintro _ (rfl|⟨k,rfl,h⟩)
    · exact Nat.zero_le _
    · obtain ⟨u,hu,l⟩ := (iff k).mp h; exact l.trans (m u hu)
end Paper.Target
