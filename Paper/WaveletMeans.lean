import Paper.WaveletSupport
import Paper.CauchyRowSelection

/-! Euclidean norm and triangular-body bounds for the midpoint-level means. -/
noncomputable section
namespace Paper.Wavelet
open Finset ScalarPrice ExactLifts TriangularLower
open scoped RealInnerProductSpace
def levelRows {D : ℕ} (k : Fin D) : Fin (2^k.val) ↪ Fin (2^D-1) :=
  ⟨fun t => rowEquiv D ⟨k,t⟩,fun i j eq => by
    have h := (rowEquiv D).injective eq
    exact eq_of_heq (Sigma.mk.inj h).2⟩

def rowEnergy {D : ℕ} (x : Vec (2^D-1)) (k : Fin D) :=
  ∑ t : Fin (2^k.val),(x (levelRows k t))^2

def levelMean {D : ℕ} (x : Vec (2^D-1)) (k : Fin D) :=
  (∑ t : Fin (2^k.val),x (levelRows k t))/Real.sqrt (2^k.val:ℕ)

theorem mean_energy {D : ℕ} (x : Vec (2^D-1)) (k : Fin D) :
    (levelMean x k)^2≤rowEnergy x k := by
  have cauchy := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin (2^k.val) => (1:ℝ)) (fun t => x (levelRows k t))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cauchy
  rw [levelMean,div_pow,Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  exact cauchy.trans_eq (mul_comm ..)

theorem sum_energies {D : ℕ} (x : Vec (2^D-1)) :
    (∑ k : Fin D,rowEnergy x k)=∑ j,(x j)^2 := by
  rw [←(rowEquiv D).sum_comp (fun j => (x j)^2),Fintype.sum_sigma]
  rfl

theorem triangular_mean {D : ℕ} {x : Vec (2^D-1)} (hx : x∈schurBody (mask _)) (k : Fin D) :
    |levelMean x k|≤1+(k.val:ℝ) := by
  let A := univ.map (levelRows k)
  have en := Lorentz.energy_subset hx A
  simp only [A,sum_map,card_map,card_univ,Fintype.card_fin] at en
  have dy := CubeRecovery.harmonic_dyadic k.val
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]; apply (mean_energy x k).trans (en.trans _)
  exact pow_le_pow_left₀ (by unfold Sylvester.harmonicSum; positivity) dy _

theorem midpoint_sum {D : ℕ} (a : Fin D → ℝ) (x : Vec (2^D-1)) :
    (∑ j,midpointDirection a j*x j)=∑ k : Fin D,a k*levelMean x k := by
  rw [←(rowEquiv D).sum_comp (fun j => midpointDirection a j*x j),Fintype.sum_sigma]
  apply sum_congr rfl; intro k _
  simp only [midpointDirection,Equiv.symm_apply_apply,weight,levelMean]
  rw [←mul_sum]
  change _ = a k * ((∑ t, x ((rowEquiv D) ⟨k,t⟩)) / _)
  ring

end Paper.Wavelet
