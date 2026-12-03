import Paper.TriangleSubsets
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort

/-! Separation in square coordinates and the harmonic Lorentz majorant. -/
noncomputable section
namespace Paper.Lorentz
open Finset ExactLifts Threshold TriangularLower
open scoped Pointwise
variable {n : ℕ}

private theorem square_polar (x : Vec n) (t : ℝ) (ht : 0<t)
    (bound : ∀ w : Vec n, (∀ z∈schurBody (mask n), ∑ i, w i*z i^2 ≤ 1) →
      ∑ i, w i*x i^2 ≤ t^2) : x ∈ t • schurBody (mask n) := by
  classical
  let K := schurBody (mask n)
  let sq := fun z : Vec n => fun i => z i^2
  let y : Vec n := t⁻¹ • x
  have hy : sq y∈sq '' K := by
    by_contra h
    have cmp : IsCompact K := by
      dsimp [K]; rw [schurBody_eq_factors]; exact factors_compact _ zero_le_one zero_le_one
    have cv : Convex ℝ (sq '' K) := by
      dsimp only [K]; rw [schurBody_eq_factors]; exact convex_coordinate_squares _ _ _
    obtain ⟨f,b,hsep,hb⟩ := geometric_hahn_banach_closed_point cv
      (cmp.image (show Continuous sq by dsimp [sq]; fun_prop)).isClosed h
    have base : (0:Vec n)∈K := by
      dsimp [K]; rw [schurBody_eq_factors]
      exact ⟨0,0,by intro v; simp; exact Finset.sum_nonneg (fun i _ => sq_nonneg _),by simp,by simp⟩
    have z0 : sq 0=0 := by funext i; simp [sq]
    have pos : 0<b := by simpa only [z0,map_zero] using hsep _ ⟨0,base,rfl⟩
    let w (i : Fin n) := f (Pi.single i 1)/b
    have lin (z : Vec n) : (∑ i, w i*z i^2)*b = f (sq z) := by
      have expand : sq z = ∑ i, (z i)^2 • Pi.single i (1:ℝ) := by
        funext j; simp [sq,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,mul_ite]
      rw [expand,map_sum,Finset.sum_mul]; apply sum_congr rfl; intro i _
      rw [map_smul,smul_eq_mul]; dsimp [w]; field_simp
    have hpol (z : Vec n) (hz : z∈K) : ∑ i, w i*z i^2 ≤ 1 := by
      apply (mul_le_mul_iff_left₀ pos).mp; rw [lin,one_mul]
      exact (hsep _ ⟨z,hz,rfl⟩).le
    have lower : 1 < ∑ i, w i*y i^2 := (mul_lt_mul_iff_left₀ pos).mp (by rw [one_mul,lin]; exact hb)
    have scale : (∑ i, w i*y i^2)*t^2 = ∑ i, w i*x i^2 := by
      rw [sum_mul]; apply sum_congr rfl; intro i _
      change w i*(t⁻¹*x i)^2*t^2=_; field_simp
    have cmp' := mul_lt_mul_of_pos_right lower (sq_pos_of_pos ht)
    rw [one_mul,scale] at cmp'
    exact (bound w hpol).not_gt cmp'
  obtain ⟨z,hz,eq⟩ := hy
  have hyK : y∈K := by
    rw [show K=factors (mask n) 1 1 from schurBody_eq_factors _] at hz ⊢
    apply factors_solid _ _ _ hz
    intro i
    have equal : z i^2=y i^2 := congrFun eq i
    exact (sq_le_sq.mp equal.ge)
  exact ⟨y,hyK,by simp [y,smul_smul,ht.ne']⟩

private theorem polar_coordinate_bound (w : Vec n)
    (hw : ∀ z∈schurBody (mask n), ∑ i, w i*z i^2 ≤ 1)
    (σ : Equiv.Perm (Fin n)) (order : Antitone (w ∘ σ)) (j : Fin n) :
    w (σ j) ≤ 2*Real.pi^2*weight j.val := by
  classical
  let A := (Iic j).map σ.toEmbedding
  have card : A.card=j.val+1 := by simp [A,Fin.card_Iic]
  have pos : 0<A.card := by omega
  let h := flatHeight A.card
  have hpos : 0<h := div_pos (harmonic_pos pos) (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))
  have hh := hw _ (flat_subset A pos)
  have he : (∑ i, w i*(if i∈A then flatHeight A.card else 0)^2) = ∑ i∈A, w i*h^2 := by
    rw [←sum_ite_mem_eq A _]; apply sum_congr rfl; intro i _; split_ifs <;> simp [h, *]
  rw [he,←Finset.sum_mul] at hh
  have tot : (A.card:ℝ)*w (σ j) ≤ ∑ i∈A,w i := by
    calc _ = ∑ _i∈A, w (σ j) := by simp
         _ ≤ _ := by
           apply sum_le_sum; intro i hi
           obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hi
           exact order (Finset.mem_Iic.mp hl)
  have test := (mul_le_mul_of_nonneg_right tot (sq_nonneg h)).trans hh
  have den : (A.card:ℝ) * h^2 = Sylvester.harmonicSum A.card ^2/(2*Real.pi^2) := by
    dsimp [h,flatHeight]; rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  rw [mul_right_comm,den] at test
  rw [weight,←card,inv_pow]
  have hsum := harmonic_pos pos
  apply (le_mul_inv_iff₀ (sq_pos_of_pos hsum)).mpr
  calc w (σ j)*Sylvester.harmonicSum A.card^2 =
       (Sylvester.harmonicSum A.card^2/(2*Real.pi^2)*w (σ j))*(2*Real.pi^2) := by field_simp
       _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right test (show 0≤2*Real.pi^2 by positivity)

theorem gauge_sq_le_phi (x : Vec n) :
    gauge (schurBody (mask n)) x ^2 ≤ 2*Real.pi^2*phi (fun i => x i^2) := by
  classical
  let p := phi (fun i => x i^2)
  have pn : 0≤p := (sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (le_phi (fun i => x i^2) (Equiv.refl _))
  let b := 2*Real.pi^2*p
  have bn : 0≤b := mul_nonneg (by positivity) pn
  suffices gauge (schurBody (mask n)) x ≤ Real.sqrt b by
    simpa only [Real.sq_sqrt bn] using pow_le_pow_left₀ (gauge_nonneg _ ) this 2
  apply le_of_forall_pos_le_add
  intro δ hδ
  let t := Real.sqrt b+δ
  have tp : 0<t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hδ
  apply gauge_le_of_mem tp.le
  apply square_polar x t tp
  intro w hw
  let σ := Tuple.sort (fun i => -w i)
  have ant : Antitone (w ∘ σ) := by
    intro i j hij; exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -w i) hij)
  calc _ = ∑ i, w (σ i)*x (σ i)^2 := (Equiv.sum_comp σ (fun i => w i*x i^2)).symm
       _ ≤ ∑ i, (2*Real.pi^2*weight i.val)*x (σ i)^2 := sum_le_sum (fun i _ =>
         mul_le_mul_of_nonneg_right (polar_coordinate_bound w hw σ ant i) (sq_nonneg _))
       _ = 2*Real.pi^2*∑ i, weight i.val*x (σ i)^2 := by simp [Finset.mul_sum,mul_assoc]
       _ ≤ b := mul_le_mul_of_nonneg_left (le_phi (fun i => x i^2) σ) (by positivity)
       _ ≤ t^2 := by
         rw [←Real.sq_sqrt bn]; apply pow_le_pow_left₀ (Real.sqrt_nonneg _); exact le_add_of_nonneg_right hδ.le

end Paper.Lorentz
