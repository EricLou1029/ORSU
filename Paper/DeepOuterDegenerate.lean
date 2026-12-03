import Paper.DeepOuter
/-! Exact degeneracies of the explicit deep-tail realization. -/
noncomputable section
namespace Paper.DeepOuter
open ScalarPrice ExactLifts PaperGeometry JointOuter Matrix Set
open scoped RealInnerProductSpace
variable {n r s : ℕ} {v : Fin n → Space n} {a : Fin n → ℝ} {A : Endom n}

private theorem factors_zero (D : Mat s r) (ρ M : ℝ) : 0∈factors D ρ M := by
  refine ⟨0,0,fun _ => ?_,by simp [sq_nonneg],?_⟩
  · simp; positivity
  · simp

theorem body_zero_amplitude (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (h : Vec r) (l : Vec s) (θ δ : ℝ) : body e h l θ δ 0={0} := by
  ext x; constructor
  · intro hx; exact norm_le_zero_iff.mp hx.1
  · rintro rfl; refine ⟨by simp,?_⟩
    have eq : mask l θ (e 0).snd.ofLp=0 := by funext j; simp [mask]
    rw [eq]; exact factors_zero ..

theorem body_no_deep (e : Space n ≃ₗᵢ[ℝ] HilbertPair (Space r) (Space s))
    (h : Vec r) (l : Vec s) (θ δ M : ℝ) (hno : ∀ j, θ≤l j) :
    body e h l θ δ M=Metric.closedBall 0 M := by
  ext x; constructor
  · intro hx; simpa using hx.1
  · intro hx; refine ⟨by simpa using hx,?_⟩
    have eq : mask l θ (e x).snd.ofLp=0 := by funext j; simp [mask,(hno j).not_gt]
    rw [eq]; exact factors_zero ..

theorem factors_zero_radius (D : Mat s r) (M : ℝ) : factors D 0 M={0} := by
  ext z; constructor
  · rintro ⟨W,c,hW,_,he⟩
    have h : action W=0 := norm_le_zero_iff.mp ((contraction_iff_opNorm _ le_rfl).mp hW)
    have hW0 : W=0 := Matrix.toEuclideanLin.injective (LinearMap.ext (fun x => by rw [map_zero]; exact DFunLike.congr_fun h x))
    subst W
    ext j; simpa using (he j).symm
  · rintro rfl; exact factors_zero ..

/-- At zero perturbation the explicit deep-tail body itself is the nominal
cutoff-eigenspace ball, including ties straddling the retained index. -/
theorem body_zero_radius (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (M : ℝ) :
    body (frameSplit hf.1 idx) (fun i => a (idx (.inl i))) (fun j => a (idx (.inr j))) (a k) 0 M
      = covarianceClass A k 0 M := by
  rw [covariance_zero_radius hA hf]
  let e := frameSplit hf.1 idx
  let l := fun j : Fin s => a (idx (.inr j))
  ext x
  change (‖x‖≤M ∧ _ ∈ factors _ (2*0) M) ↔ ‖x‖≤M ∧ ∀ i, a i<a k → ⟪v i,x⟫=0
  rw [mul_zero,factors_zero_radius,Set.mem_singleton_iff]
  apply and_congr_right; intro _
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := idx.surjective i
    cases j with
    | inl j => exact ((hf.2.1 (hh j)).not_gt hi).elim
    | inr j =>
      have eq := congrFun h j
      simpa [mask,hi,tail_coordinate] using eq
  · intro h; funext j
    dsimp only [mask]; split_ifs with hj
    · exact (tail_coordinate hf.1 idx x j).trans (h _ hj)
    · rfl
end Paper.DeepOuter

