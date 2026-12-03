import Paper.Threshold
import Mathlib.Data.Finset.Sort

/-! Classification of a finite chain of nonempty row supports. -/
noncomputable section
namespace Paper.Threshold
open Finset ExactLifts
variable {s r k : ℕ}

def support (D : Mat s r) (j : Fin s) : Finset (Fin r) := univ.filter (fun i => D j i=1)
def rowCount (D : Mat s r) := (univ.image (support D)).card

/-- The level of a zero column is k. Every level strictly below k is represented
both by a row and by a column, so the lower triangular mask occurs as a submatrix. -/
structure ChainCodes (D : Mat s r) (k : ℕ) where
  row : Fin s → Fin k
  col : Fin r → ℕ
  rows : Function.Surjective row
  cols : ∀ t : Fin k, ∃ i, col i = t.val
  pattern : ∀ j i, D j i = if col i ≤ (row j).val then 1 else 0

theorem nested_codes (D : Mat s r) (binary : ∀ j i, D j i=0 ∨ D j i=1)
    (nonempty : ∀ j, (support D j).Nonempty)
    (chain : ∀ j l, support D j ⊆ support D l ∨ support D l ⊆ support D j) :
    Nonempty (ChainCodes D (rowCount D)) := by
  classical
  let A := univ.image (support D)
  let B := A.image Finset.card
  have comparable {a b : Finset (Fin r)} (ha : a∈A) (hb : b∈A) : a⊆b ∨ b⊆a := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨l,_,rfl⟩ := mem_image.mp hb
    exact chain j l
  have subset {a b : Finset (Fin r)} (ha : a∈A) (hb : b∈A) (h : a.card≤b.card) : a⊆b := by
    rcases comparable ha hb with yes | rev
    · exact yes
    · exact (Finset.eq_of_subset_of_card_le rev h).symm.subset
  have card : B.card = rowCount D := Finset.card_image_of_injOn (by
    intro a ha b hb h; exact Finset.Subset.antisymm (subset ha hb (le_of_eq h)) (subset hb ha (le_of_eq h.symm)))
  let e := B.orderIsoOfFin card
  have rmem (j) : support D j ∈ A := mem_image_of_mem _ (mem_univ j)
  let row := fun j => e.symm ⟨(support D j).card,mem_image_of_mem _ (rmem j)⟩
  have size (j) : (e (row j)).val = (support D j).card := by simp [row]
  have rows : Function.Surjective row := by
    intro t
    obtain ⟨a,ha,h⟩ := mem_image.mp (e t).property
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    refine ⟨j,e.injective (Subtype.ext ((size j).trans h))⟩
  let rep := fun t => (rows t).choose
  have reps (t) : row (rep t)=t := (rows t).choose_spec
  let L := fun t => support D (rep t)
  have sz (t) : (L t).card=(e t).val :=
    (size (rep t)).symm.trans (congrArg (fun q => (e q).val) (reps t))
  have monoL {a b} (h : a≤b) : L a ⊆ L b :=
    subset (rmem _) (rmem _) (by rw [sz,sz]; exact e.monotone h)
  have matchRow (j) : L (row j) = support D j := by
    have eq := (sz (row j)).trans (size j)
    exact Finset.Subset.antisymm (subset (rmem _) (rmem _) eq.le) (subset (rmem _) (rmem _) eq.ge)
  let appears := fun i => univ.filter (fun t => i∈L t)
  let col (i : Fin r) := if h : (appears i).Nonempty then ((appears i).min' h).val else rowCount D
  have mem (i t) : i∈L t ↔ col i ≤ (t : Fin (rowCount D)).val := by
    dsimp only [col]; split_ifs with h
    · constructor
      · intro hi; exact min'_le (appears i) t (mem_filter.mpr ⟨mem_univ t,hi⟩)
      · intro hi
        exact monoL (show (appears i).min' h ≤ t from hi)
          ((mem_filter.mp (min'_mem _ h)).2)
    · exact iff_of_false (fun hi => h ⟨t,mem_filter.mpr ⟨mem_univ _,hi⟩⟩) (Nat.not_le.mpr t.isLt)
  refine ⟨⟨row,col,rows,?_,?_⟩⟩
  · intro t
    by_cases h : t.val=0
    · obtain ⟨i,hi⟩ := nonempty (rep t)
      exact ⟨i,Nat.le_antisymm ((mem i t).mp hi) (by omega)⟩
    · let p : Fin (rowCount D) := ⟨t.val-1,by omega⟩
      have pt : p<t := by change t.val-1<t.val; omega
      obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card
        (show (L p).card < (L t).card by rw [sz,sz]; exact e.strictMono pt)
      have hi' := (mem i t).mp hi
      have hn' := (mem i p).not.mp hn
      exact ⟨i,by change ¬col i ≤ t.val-1 at hn'; omega⟩
  · intro j i
    have hm := mem i (row j)
    rw [matchRow] at hm; simp [support] at hm
    split_ifs with hc
    · exact hm.mpr hc
    · exact (binary j i).resolve_right (fun he => hc (hm.mp he))

theorem threshold_codes (g : Vec s) (a : Vec r) {i₀ : Fin r} (hz : a i₀=0) :
    Nonempty (ChainCodes (threshold g a) (rowCount (threshold g a))) := by
  obtain ⟨binary,ones,chain⟩ := threshold_mask g a hz
  apply nested_codes _ binary (fun j => ⟨i₀,by simp [support,ones]⟩)
  intro j l
  simpa [support,Finset.subset_iff] using chain j l

end Paper.Threshold
