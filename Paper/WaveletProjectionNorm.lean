import Paper.WaveletProjection

/-! The exact operator norm of the projection in positive output dimension. -/
noncomputable section
namespace Paper.Wavelet
open ScalarPrice Finset
private def rowIndicator {D : ℕ} (k : Fin D) : Space (2^D-1) :=
  WithLp.toLp 2 (fun i => if ((rowEquiv D).symm i).1=k then 1 else 0)

private theorem indicator_row {D : ℕ} (k l : Fin D) (t : Fin (2^l.val)) :
    rowIndicator k (levelRows l t)=(if l=k then 1 else 0) := by
  change (if ((rowEquiv D).symm ((rowEquiv D) ⟨l,t⟩)).1=k then _ else _)=_
  rw [Equiv.symm_apply_apply]

private theorem indicator_norm {D : ℕ} (k : Fin D) : ‖rowIndicator k‖=Real.sqrt (2^k.val:ℕ) := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (by positivity),←sum_energies (rowIndicator k).ofLp]
  all_goals
    have en (l : Fin D) : rowEnergy (rowIndicator k).ofLp l=(if l=k then ((2^l.val:ℕ):ℝ) else 0) := by
      unfold rowEnergy; simp_rw [indicator_row]; split <;> simp
    simp [en]
private theorem indicator_mean {D : ℕ} (k : Fin D) :
    levelMean (rowIndicator k).ofLp k=Real.sqrt (2^k.val:ℕ) := by
  unfold levelMean; simp only [indicator_row,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [div_eq_iff (by positivity)]; exact (Real.mul_self_sqrt (by positivity)).symm

theorem norm_cubeProjection_eq {d : ℕ} (hd : 0<d) : ‖cubeProjection d‖=1/256 := by
  apply le_antisymm (norm_cubeProjection d)
  let j : Fin d := ⟨0,hd⟩
  let k := chosenLevel j
  let x := rowIndicator k
  have de : denom j=256 := by norm_num [denom,j,blockWidth]
  have coord := (PiLp.norm_apply_le (cubeProjection d x) j).trans ((cubeProjection d).le_opNorm x)
  rw [Real.norm_eq_abs,cubeProjection_apply,de,abs_div] at coord
  change |levelMean (rowIndicator k).ofLp k|/|256|≤‖cubeProjection d‖*‖rowIndicator k‖ at coord
  rw [indicator_norm,indicator_mean,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num : 0<(256:ℝ))] at coord
  exact (mul_le_mul_iff_left₀ (by positivity : 0<Real.sqrt (2^k.val:ℕ))).mp
    (by rw [one_div_mul_eq_div]; exact coord)

end Paper.Wavelet
