import Paper.PairedSpectra


/-! The two positive diagonal covariances with identical discarded spectrum and cutoff gap. -/
noncomputable section
namespace Paper.PairedSpectra
open ScalarPrice ExactLifts Threshold Set Real
open scoped RealInnerProductSpace

variable {n : ℕ}

def cutoff (hn : 0<n) : Fin (n+n) := ⟨n-1,by omega⟩
def base (n : ℕ) (R : ℝ) := 2*R^(n-1)
def retained (vary : Bool) (R : ℝ) (i : Fin n) : ℝ :=
  base n R + if vary then offset R i.rev else 0
def discarded (R : ℝ) (j : Fin n) := base n R-gap R j
def spectrum (vary : Bool) (n : ℕ) (R : ℝ) : Fin (n+n) → ℝ :=
  Fin.addCases (retained vary R) (discarded R)
def covariance (vary : Bool) (n : ℕ) (R : ℝ) : Endom (n+n) :=
  Sylvester.diagonal (EuclideanSpace.basisFun _ ℝ) (spectrum vary n R)
def indices (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n+n) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv

@[simp] theorem spec_head (vary : Bool) (R : ℝ) (i : Fin n) :
    spectrum vary n R (indices n (.inl i))=base n R + if vary then offset R i else 0 := by
  simp [indices,spectrum,retained,Fin.revPerm]
@[simp] theorem spec_tail (vary : Bool) (R : ℝ) (j : Fin n) :
    spectrum vary n R (indices n (.inr j))=base n R-gap R j := by
  change spectrum vary n R (Fin.natAdd n j)=_
  rw [spectrum,Fin.addCases_right]; rfl

theorem head_index (hn : 0<n) (i : Fin n) : indices n (.inl i) ≤ cutoff hn := by
  change i.rev.val≤n-1; omega
theorem tail_index (hn : 0<n) (j : Fin n) : cutoff hn < indices n (.inr j) := by
  change n-1<n+j.val; omega
theorem spec_cutoff (vary : Bool) (hn : 0<n) (R : ℝ) : spectrum vary n R (cutoff hn)=base n R := by
  let i : Fin n := ⟨0,hn⟩
  have e : indices n (.inl i)=cutoff hn := by
    apply Fin.ext; change n-(0+1)=n-1; omega
  rw [←e,spec_head]; cases vary <;> simp [offset,i]

theorem gap_one (hn : 0<n) (R : ℝ) : gap R (⟨0,hn⟩ : Fin n)=1 := by simp [gap]
theorem gap_bounds {R : ℝ} (hR : 1≤R) (j : Fin n) : 1≤gap R j ∧ gap R j≤R^(n-1) :=
  ⟨one_le_pow₀ hR,pow_le_pow_right₀ hR (show j.val≤n-1 by omega)⟩
theorem gap_monotone {R : ℝ} (hR : 1≤R) : Monotone (gap (n:=n) R) :=
  fun _ _ h => pow_le_pow_right₀ hR h
theorem offset_nonneg {R : ℝ} (hR : 1≤R) (i : Fin n) : 0≤offset R i := by
  unfold offset; split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (zero_le_one.trans hR) _
theorem offset_monotone {R : ℝ} (hR : 1≤R) : Monotone (offset (n:=n) R) := by
  intro i j ij
  by_cases z : i.val=0
  · simpa only [offset,if_pos z] using offset_nonneg hR j
  have p : j.val≠0 := by change i.val≤j.val at ij; omega
  simp only [offset,if_neg z,if_neg p]
  apply Real.rpow_le_rpow_of_exponent_le hR
  gcongr; exact_mod_cast (show i.val≤j.val from ij)

theorem spectrum_antitone (vary : Bool) {R : ℝ} (hR : 1≤R) : Antitone (spectrum vary n R) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h <;>
    simp only [spectrum,Fin.addCases_left,Fin.addCases_right]
  · cases vary
    · simp [retained]
    · simp only [retained,if_true,add_le_add_iff_left]
      exact offset_monotone hR (Fin.rev_le_rev.mpr (show i≤j from h))
  · have g := (gap_bounds hR j).1
    have o := offset_nonneg hR i.rev
    cases vary <;> simp [discarded,retained] <;> linarith
  · change n+i.val≤j.val at h; omega
  · exact sub_le_sub_left (gap_monotone hR (show i≤j by change n+i.val≤n+j.val at h; exact Nat.le_of_add_le_add_left h)) _

theorem spectrum_pos (vary : Bool) {R : ℝ} (hR : 1≤R) (i : Fin (n+n)) : 0<spectrum vary n R i := by
  have b : 0<R^(n-1) := pow_pos (zero_lt_one.trans_le hR) _
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · have o := offset_nonneg hR i.rev
    cases vary <;> simp [spectrum,retained,base] <;> linarith
  · have g := (gap_bounds hR j).2
    rw [spectrum,Fin.addCases_right]; unfold discarded base; linarith

theorem ordered_frame (vary : Bool) {R : ℝ} (hR : 1≤R) :
    OrderedFrame (covariance vary n R) (EuclideanSpace.basisFun _ ℝ) (spectrum vary n R) :=
  ⟨(EuclideanSpace.basisFun _ ℝ).orthonormal,spectrum_antitone vary hR,fun i => Sylvester.diagonal_basis _ _ i⟩

theorem covariance_positive (vary : Bool) {R : ℝ} (hR : 1≤R) : (covariance vary n R).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ (fun i _ => (InnerProductSpace.isPositive_rankOne_self _).smul_of_nonneg (spectrum_pos vary hR i).le)

theorem deep_all (vary : Bool) (hn : 0<n) {R : ℝ} (hR : 1≤R) (j : Fin n) :
    j∈range (Function.Embedding.refl (Fin n)) ↔ spectrum vary n R (indices n (.inr j))<spectrum vary n R (cutoff hn)-2*(1/4:ℝ) := by
  rw [spec_tail,spec_cutoff]; have g := (gap_bounds hR j).1
  exact ⟨fun _ => by linarith,fun _ => ⟨j,rfl⟩⟩

theorem model_symbol (vary : Bool) (hn : 0<n) (R : ℝ) :
    Threshold.cauchy (fun j => spectrum vary n R (cutoff hn)-spectrum vary n R (indices n (.inr j)))
      (fun i => spectrum vary n R (indices n (.inl i))-spectrum vary n R (cutoff hn)) =
      Threshold.cauchy (gap R) (if vary then offset R else (0:Vec n)) := by
  apply Matrix.ext; intro j i
  simp only [Threshold.cauchy,spec_cutoff,spec_tail,spec_head,sub_sub_cancel,add_sub_cancel_left]
  cases vary <;> rfl

end Paper.PairedSpectra
