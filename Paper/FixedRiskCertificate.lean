import Paper.FixedFiber
import Paper.FixedLinear

/-! Common-datum certificates for the positive-radius experiment in Appendix J. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric Filter PaperGeometry LocalGraph VectorRisk
open scoped RealInnerProductSpace Pointwise Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
variable (c : Geometry E F) (O : HilbertPair E F →L[ℝ] N) (T : HilbertPair E F →L[ℝ] G)

omit [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] in
private theorem tuple_radii {m : ℕ} (u : Fin m → G) :
    {r : ℝ | 0≤r ∧ ∃ x,∀ z∈range u, ‖x-z‖≤r}.Nonempty := by
  obtain ⟨b,h⟩ := (finite_range u).isCompact.bddAbove_image continuous_norm.continuousOn
  exact ⟨max 0 b,le_max_left _ _,0,fun z hz => by simpa using (h (mem_image_of_mem _ hz)).trans (le_max_right 0 b)⟩

theorem tuple_affine {m : ℕ} (u : Fin m → G) (x : G) {s : ℝ} (hs : 0<s) :
    fiberRadius (range fun i => x+s • u i)=s*fiberRadius (range u) := by
  let v := fun i => x+s • u i
  have bound (S : Set G) : BddBelow {r : ℝ | 0≤r ∧ ∃ x, ∀ z∈S, ‖x-z‖≤r} :=
    ⟨0,fun _ h => h.1⟩
  apply le_antisymm
  · rw [mul_comm s,←div_le_iff₀ hs]
    apply le_csInf (tuple_radii u)
    rintro r ⟨hr,b,hb⟩; apply (div_le_iff₀ hs).mpr
    apply csInf_le (bound _); refine ⟨mul_nonneg hr hs.le,x+s • b,?_⟩
    rintro _ ⟨i,rfl⟩; rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_comm r]
    exact mul_le_mul_of_nonneg_left (hb _ (mem_range_self i)) hs.le
  · apply le_csInf (tuple_radii v)
    rintro r ⟨hr,b,hb⟩
    rw [mul_comm,←le_div_iff₀ hs]
    apply csInf_le (bound _); refine ⟨div_nonneg hr hs.le,s⁻¹ • (b-x),?_⟩
    rintro _ ⟨i,rfl⟩
    have eq : s⁻¹ • (b-x)-u i=s⁻¹ • (b-v i) := by
      dsimp [v]; rw [←sub_sub]; simp only [smul_sub,inv_smul_smul₀ hs.ne']
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (mem_range_self i)) (inv_pos.mpr hs).le

section
variable [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G]

def actualRelation (δ ν : ℝ) : Set (N × G) :=
  (fun p : HilbertPair E F × N => (O p.1+p.2,T p.1)) '' (c.K δ ×ˢ closedBall 0 (ν*δ))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] [FiniteDimensional ℝ G]
  [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G] in
theorem actual_fiber (δ ν : ℝ) (y : N) :
    {z : G | (y,z)∈actualRelation c O T δ ν}=fiber (c.K δ) O T (ν*δ) y := by
  ext z; constructor
  · rintro ⟨⟨x,e⟩,⟨hx,he⟩,eq⟩
    have e1 : O x+e=y := congrArg Prod.fst eq
    have e2 : T x=z := congrArg Prod.snd eq
    exact ⟨x,⟨hx,by simpa [←e1] using he⟩,e2⟩
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨(x,y-O x),⟨hx,by simpa using he⟩,by simp⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
  [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G] in
theorem actual_compact (δ ν : ℝ) : IsCompact (actualRelation c O T δ ν) :=
  ((c.compact δ).prod (isCompact_closedBall _ _)).image
    (((O.continuous.comp continuous_fst).add continuous_snd).prodMk (T.continuous.comp continuous_fst))

theorem risk_width {ν δ : ℝ} (hn : (c.K δ).Nonempty) (he : 0≤ν*δ) :
    risk (c.K δ) O T (ν*δ)=width (actualRelation c O T δ ν) := by
  rw [risk_eq_sup_fiberRadius (c.compact _) hn O T he]
  unfold width
  simp_rw [actual_fiber]
  congr 2; ext y; change (fiber (c.K δ) O T (ν*δ) y).Nonempty ↔ _
  rw [←actual_fiber]; rfl

/-- Radius of a tuple of original targets at one datum is a lower bound on risk. -/
theorem common_tuple_le {ν δ : ℝ} (hn : (c.K δ).Nonempty) (he : 0≤ν*δ)
    {m : ℕ} [Nonempty (Fin m)] (u : Fin m → G) (y : N)
    (h : ∀ i,(y,u i)∈actualRelation c O T δ ν) :
    fiberRadius (range u) ≤ risk (c.K δ) O T (ν*δ) := by
  let i := Classical.arbitrary (Fin m)
  have hc := actual_compact c O T δ ν
  obtain ⟨_,_,_,_,hm⟩ := width_certificate hc ⟨_,h i⟩
  rw [risk_width c O T hn he]
  apply (radius_mono_compact (U:={z : G | (y,z)∈actualRelation c O T δ ν}) (by rintro _ ⟨j,rfl⟩; exact h j) ?_).trans (hm y ⟨_,h i⟩)
  exact (hc.image continuous_snd).of_isClosed_subset (hc.isClosed.preimage (continuous_const.prodMk continuous_id))
    (fun z hz => ⟨(y,z),hz,rfl⟩)

end
end Paper.FixedExperiment
