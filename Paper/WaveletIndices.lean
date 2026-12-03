import Paper.TriangularLower

/-! Midpoint levels as a partition of the ordered, interior dyadic grid. -/
noncomputable section
namespace Paper.Wavelet
open Finset

abbrev Row (D : ℕ) := (k : Fin D) × Fin (2^k.val)
abbrev Interval (D : ℕ) := (l : Fin (D-1)) × Fin (2^l.val)

def boundary (D : ℕ) (y : Row D) := 2^(D-y.1.val-1)*(2*y.2.val+1)

theorem boundary_pos {D : ℕ} (y : Row D) : 0<boundary D y := by unfold boundary; positivity
theorem boundary_lt {D : ℕ} (y : Row D) : boundary D y<2^D := by
  have h := Nat.mul_lt_mul_of_pos_left (show 2*y.2.val+1<2*(2^y.1.val) by omega) (by positivity : 0<2^(D-y.1.val-1))
  apply h.trans_eq
  rw [←Nat.pow_succ',←pow_add]; congr 1; omega

def rowIndex {D : ℕ} (y : Row D) : Fin (2^D-1) := ⟨boundary D y-1,by have := boundary_pos y; have := boundary_lt y; omega⟩

private theorem odd_levels {a b p q : ℕ} (h : 2^a*(2*p+1)=2^b*(2*q+1)) : a=b := by
  suffices lower : ∀ a b p q : ℕ, a<b → 2^a*(2*p+1) ≠ 2^b*(2*q+1) by
    rcases lt_trichotomy a b with h'|h'|h'
    · exact (lower _ _ _ _ h' h).elim
    · exact h'
    · exact (lower _ _ _ _ h' h.symm).elim
  intro i j p q hj eq
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  have je : j=i+(k+1) := by omega
  rw [je,pow_add,Nat.mul_assoc] at eq
  have key := Nat.eq_of_mul_eq_mul_left (show 0<2^i by positivity) eq
  rw [pow_succ',Nat.mul_assoc] at key; omega

theorem row_injective (D : ℕ) : Function.Injective (rowIndex (D:=D)) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ eq
  have ev := congrArg Fin.val eq
  change boundary D ⟨k,i⟩-1=boundary D ⟨l,j⟩-1 at ev
  have eb : boundary D ⟨k,i⟩=boundary D ⟨l,j⟩ := by have := boundary_pos (D:=D) ⟨k,i⟩; have := boundary_pos (D:=D) ⟨l,j⟩; omega
  have ord := odd_levels eb
  have kl : k=l := Fin.ext (by change D-k.val-1=D-l.val-1 at ord; omega)
  subst l
  have ij : i=j := by
    apply Fin.ext; have h := Nat.eq_of_mul_eq_mul_left (show 0<2^(D-k.val-1) by positivity) eb
    change 2*i.val+1=2*j.val+1 at h; omega
  subst j; rfl

theorem row_count (D : ℕ) : Fintype.card (Row D)=2^D-1 := by
  have sum : (∑ i : Fin D,2^i.val)+1=2^D := by
    induction D with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last]
      rw [pow_succ]; omega
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; omega

def rowEquiv (D : ℕ) : Row D ≃ Fin (2^D-1) :=
  Equiv.ofBijective rowIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨row_injective D,(row_count D).trans (Fintype.card_fin _).symm⟩)

end Paper.Wavelet
