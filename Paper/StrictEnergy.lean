import Paper.HyperplaneReduction
import Paper.SupportingRay
import Paper.HyperplaneEnergyContacts

noncomputable section
namespace Paper.HyperplaneEnergy
open Set ScalarPrice
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Theorem 6.5, strict energy for any nonempty family of real hyperplanes. -/
theorem strict_energy {N : Set E} (hne : N.Nonempty) (hu : ∀ n ∈ N, ‖n‖ = 1)
    {v : E} (hv : v ∈ convexHull ℝ (slices N)) :
    ∃ n ∈ N, ∃ m ∈ N, ∃ x y : E, ⟪x,n⟫ = 0 ∧ ⟪y,m⟫ = 0 ∧
      v=x+y ∧ ‖x‖^2+‖y‖^2<1 := by
  classical
  obtain ⟨n,hn⟩ := hne
  by_cases zero : v = 0
  · exact ⟨n,hn,n,hn,0,0,by simp,by simp,by simpa using zero,by norm_num⟩
  obtain ⟨F,hfin,⟨m,hm⟩,hFN,hvF⟩ := finite_slice_representation hv
  let C := convexHull ℝ (slices F)
  by_cases full : Submodule.span ℝ C = ⊤
  · have h0 : (0:E) ∈ slices F := ⟨by simp,m,hm,by simp⟩
    obtain ⟨t,ht,htv,l,hl,hpos,hub⟩ := supported_ray
      (compact_convexHull (slices_compact hfin)) (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ h0) (fun _ => slice_hull_symmetric) (fun _ => norm_le_of_mem_slice_hull)
      full hvF zero
    obtain ⟨ι,_,z,α,hz,_,hα,h1,hrep⟩ := eq_pos_convex_span_of_mem_convexHull htv
    have ne : Nonempty ι := by
      by_contra! h
      simp at h1
    have hslice (i : ι) : z i ∈ slices F := hz (mem_range_self i)
    choose a ha ho using fun i => (hslice i).2
    have hmax (i : ι) : ⟪l,z i⟫ ≤ ⟪l,t • v⟫ := hub _ (subset_convexHull ℝ _ (hslice i))
    have hmean : ∑ i, α i * ⟪l,z i⟫ = ⟪l,t • v⟫ := by
      conv_rhs => rw [← hrep]
      simp [inner_sum,real_inner_smul_right]
    have hs : ∑ i, α i * (⟪l,t • v⟫ - ⟪l,z i⟫) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h1,one_mul,hmean,sub_self]
    have same (i : ι) : ⟪l,z i⟫ = ⟪l,t • v⟫ := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (hα j).le (sub_nonneg.mpr (hmax j)))).mp hs i (Finset.mem_univ _)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hα i).ne')).symm
    obtain ⟨i,j,x,y,hx,hy,hvxy,henergy⟩ := contact_decomposition α hα h1 a z l hl hpos
      (fun i => hu _ (hFN (ha i))) (fun i => (hslice i).1) ho same
      (fun i y hy hny => hub _ (subset_convexHull ℝ _ ⟨hny,a i,ha i,hy⟩))
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hinv : |t⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr htpos)]; exact inv_le_one_of_one_le₀ ht
    have he (u : E) : ‖t⁻¹ • u‖^2 ≤ ‖u‖^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hinv
    refine ⟨a i,hFN (ha i),a j,hFN (ha j),t⁻¹ • x,t⁻¹ • y,by simp [real_inner_smul_left,hx],
      by simp [real_inner_smul_left,hy],?_,(add_le_add (he x) (he y)).trans_lt henergy⟩
    have hxy : t • v = x + y := hrep.symm.trans hvxy
    simpa [smul_smul,htpos.ne',smul_add] using congrArg (fun p : E => t⁻¹ • p) hxy
  · have orth := slice_hull_single_plane hm (hu m (hFN hm)) full hvF
    let y := (1/2 : ℝ) • v
    have horth : ⟪y,m⟫ = 0 := by simp [y,real_inner_smul_left,orth]
    have hy : ‖y‖ ≤ 1/2 := by
      have hb := norm_le_of_mem_slice_hull hv
      simp only [y,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg y) hy 2
    exact ⟨m,hFN hm,m,hFN hm,y,y,horth,horth,by dsimp [y]; module,by linarith⟩

end Paper.HyperplaneEnergy
