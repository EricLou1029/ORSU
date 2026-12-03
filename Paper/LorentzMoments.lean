import Paper.LorentzLayers
/-! The dimension-free fourth-moment inequality of Appendix G. -/
noncomputable section
namespace Paper.Lorentz
open MeasureTheory Finset Real
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

theorem phi_perm (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : phi (z ∘ σ)=phi z := by
  apply le_antisymm
  · apply phi_le; intro τ; exact le_phi z (τ.trans σ)
  · apply phi_le; intro τ
    simpa [Function.comp_def] using le_phi (z ∘ σ) (τ.trans σ.symm)

theorem phi_continuous : Continuous (phi (n:=n)) := by
  unfold phi
  apply Continuous.finset_sup'_apply
  intro σ _; fun_prop

private theorem ordered_moment (a : Fin n → ℝ) (ha : Antitone a) (hap : ∀ i, 0≤a i)
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, MemLp (Z i) 2 μ) (unit : ∀ i, lpNorm (Z i) 2 μ≤1)
    (nn : ∀ i ω, 0≤Z i ω) :
    MemLp (fun ω => phi (fun i => a i*Z i ω)) 2 μ ∧
      lpNorm (fun ω => phi (fun i => a i*Z i ω)) 2 μ≤√65*phi a := by
  classical
  obtain ⟨d,hd,layer,total⟩ := decreasing_layers a ha hap
  let A := fun t : Fin n => √(65*((t.val:ℝ)+1))*weight t.val
  let G := fun t => (d t*A t) • prefixLength t Z
  have m (t) : MemLp (G t) 2 μ := (prefixLength_L2 t Z hZ unit).1.const_smul _
  have finite : MemLp (∑ t, G t) 2 μ := by
    rw [show (∑ t, G t)=(fun ω => ∑ t, G t ω) by funext ω; simp]
    exact memLp_finsetSum univ (fun i _ => m i)
  have bd (ω : Ω) : ‖phi (fun i => a i*Z i ω)‖ ≤ (∑ t, G t) ω := by
    rw [Real.norm_eq_abs,abs_of_nonneg (phi_nonneg (fun i => mul_nonneg (hap i) (nn i ω))),Finset.sum_apply]
    apply (layers_phi a d hd layer (fun i => Z i ω)).trans
    apply sum_le_sum; intro t _
    change d t * _ ≤ (d t*A t)*prefixLength t Z ω
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (phi_prefix _) (hd t)
  have meas : AEMeasurable (fun ω => (fun i => a i*Z i ω)) μ := by
    apply aemeasurable_pi_lambda
    intro i; exact aemeasurable_const.mul (hZ i).aestronglyMeasurable.aemeasurable
  refine ⟨finite.mono' ((phi_continuous.measurable.comp_aemeasurable meas).aestronglyMeasurable) (ae_of_all _ bd),?_⟩
  apply (lpNorm_mono_real finite bd).trans
  apply (lpNorm_sum_le (fun i _ => m i) (by norm_num)).trans
  calc ∑ t, lpNorm (G t) 2 μ ≤ ∑ t, √65*(d t*W t) := by
        apply sum_le_sum; intro t _
        have hp : 0≤A t := mul_nonneg (sqrt_nonneg _) (weight_pos _).le
        dsimp only [G]; rw [lpNorm_const_smul]; change |d t*A t| * _≤_
        rw [abs_of_nonneg (mul_nonneg (hd t) hp)]
        calc _ ≤ (d t*A t)*√((t.val:ℝ)+1) := mul_le_mul_of_nonneg_left (prefixLength_L2 t Z hZ unit).2 (mul_nonneg (hd t) hp)
             _ = √65*(d t*(((t.val:ℝ)+1)*weight t.val)) := by
               dsimp [A]; rw [sqrt_mul (by norm_num : (0:ℝ)≤65)]
               nlinarith only [congrArg (fun x : ℝ => √65*d t*weight t.val*x) (sq_sqrt (show (0:ℝ)≤t.val+1 by positivity))]
             _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weight_W t) (hd t)) (sqrt_nonneg _)
       _ ≤ _ := by rw [←mul_sum,total]; exact mul_le_mul_of_nonneg_left (le_phi a (Equiv.refl _)) (sqrt_nonneg _)

/-- For arbitrary correlated nonnegative variables Y with finite second
moments, the harmonic envelope has L² norm at most √65 times the envelope
of the separate coordinate L² norms. -/
theorem envelope_moments (Y : Fin n → Ω → ℝ) (hY : ∀ i, MemLp (Y i) 2 μ)
    (nn : ∀ i ω, 0≤Y i ω) :
    MemLp (fun ω => phi (fun i => Y i ω)) 2 μ ∧
      lpNorm (fun ω => phi (fun i => Y i ω)) 2 μ ≤ √65*phi (fun i => lpNorm (Y i) 2 μ) := by
  classical
  let a := fun i => lpNorm (Y i) 2 μ
  let σ := Tuple.sort (fun i => -(a i))
  let b := a ∘ σ
  have ha : Antitone b := by
    intro i j hij
    have h := Tuple.monotone_sort (fun i => -(a i)) hij
    exact neg_le_neg_iff.mp h
  have bp (i) : 0≤b i := lpNorm_nonneg
  let Z := fun i => (b i)⁻¹ • Y (σ i)
  have mz (i) : MemLp (Z i) 2 μ := (hY (σ i)).const_smul _
  have normz (i) : lpNorm (Z i) 2 μ≤1 := by
    dsimp only [Z]; rw [lpNorm_const_smul]
    change |(b i)⁻¹| * b i≤1
    rw [abs_of_nonneg (inv_nonneg.mpr (bp i))]
    by_cases h : b i=0 <;> simp [h]
  have nz (i ω) : 0≤Z i ω := mul_nonneg (inv_nonneg.mpr (bp i)) (nn _ _)
  obtain ⟨m,bound⟩ := ordered_moment b ha bp Z mz normz nz
  have zz (i) : ∀ᵐ ω ∂μ, b i*Z i ω=Y (σ i) ω := by
    by_cases h : b i=0
    · have hy := (lpNorm_eq_zero (hY (σ i)) (by norm_num)).mp h
      filter_upwards [hy] with ω hw; simp [h,hw]
    · filter_upwards with ω
      change b i*((b i)⁻¹*Y (σ i) ω)=_
      rw [←mul_assoc,mul_inv_cancel₀ h,one_mul]
  have eq : (fun ω => phi (fun i => b i*Z i ω)) =ᵐ[μ] (fun ω => phi (fun i => Y i ω)) := by
    filter_upwards [ae_all_iff.mpr zz] with ω hω
    rw [show (fun i => b i*Z i ω)=(fun i => Y i ω) ∘ σ from funext hω,phi_perm]
  have m' := (memLp_congr_ae eq).mp m
  have ne : lpNorm (fun ω => phi (fun i => b i*Z i ω)) 2 μ=lpNorm (fun ω => phi (fun i => Y i ω)) 2 μ := by
    rw [←toReal_eLpNorm m.aestronglyMeasurable,←toReal_eLpNorm m'.aestronglyMeasurable,eLpNorm_congr_ae eq]
  rw [ne,show phi b=phi a from phi_perm a σ] at bound
  exact ⟨m',bound⟩
end Paper.Lorentz


