import Paper.TriangleSubsets
import Paper.ThresholdGauge

/-! The reverse Lorentz estimate for elements of the triangular body. -/
noncomputable section
namespace Paper.Lorentz
open Finset ExactLifts TriangularLower Sylvester

private theorem log_step (k : ℕ) :
    harmonicSum (k+1)^2*(weight k-weight (k+1)) ≤
      2*Real.log (harmonicSum (k+2))-2*Real.log (harmonicSum (k+1)) := by
  let a := harmonicSum (k+1)
  let b := harmonicSum (k+2)
  have ap : 0<a := harmonic_pos (by omega)
  have bp : 0<b := harmonic_pos (by omega)
  have log := Real.log_le_sub_one_of_pos (sq_pos_of_pos (div_pos ap bp))
  rw [Real.log_pow,Real.log_div ap.ne' bp.ne'] at log
  change a^2*(a⁻¹^2-b⁻¹^2) ≤ 2*Real.log b-2*Real.log a
  rw [show a^2*(a⁻¹^2-b⁻¹^2)=1-(a/b)^2 by field_simp]
  linarith

private theorem weighted_partial (v : ℕ → ℝ) (N : ℕ)
    (e : ∀ m≤N+1, ∑ i∈range m, v i ≤ harmonicSum m^2) :
    ∑ i∈range (N+1), weight i*v i ≤
      (∑ i∈range (N+1),v i)*weight N+2*Real.log (harmonicSum (N+1)) := by
  induction N with
  | zero => norm_num [harmonicSum,mul_comm]
  | succ k ih =>
    have prev := ih (fun m hm => e m (hm.trans (Nat.le_succ _)))
    have diff := mul_le_mul_of_nonneg_right (e (k+1) (Nat.le_succ _))
      (sub_nonneg.mpr (weight_antitone (Nat.le_succ k)))
    have log := log_step k
    rw [sum_range_succ,sum_range_succ (f:=v)]
    linarith

theorem phi_triangle {n : ℕ} (hn : 0<n) {x : Vec n} (hx : x∈schurBody (mask n)) :
    phi (fun i => x i^2) ≤ 1+2*Real.log (harmonicSum n) := by
  classical
  apply phi_le
  intro σ
  let v (i : ℕ) := if hi : i<n then x (σ ⟨i,hi⟩)^2 else 0
  have agree (i : Fin n) : v i.val=x (σ i)^2 := dif_pos i.isLt
  have sq (m : ℕ) (hm : m≤n) : ∑ i∈range m,v i ≤ harmonicSum m^2 := by
    let emb : Fin m ↪ Fin n := (Fin.castLEEmb hm).trans σ.toEmbedding
    let A := univ.map emb
    have h := energy_subset hx A
    simp only [A,sum_map,card_map,card_univ,Fintype.card_fin] at h
    calc _ = ∑ i : Fin m, x (emb i)^2 := by
            rw [←Fin.sum_univ_eq_sum_range]
            apply sum_congr rfl; intro i _; exact dif_pos (i.isLt.trans_le hm)
         _ ≤ _ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := weighted_partial v k sq
  have norm : harmonicSum (k+1)^2*weight k=1 := by
    rw [weight,←mul_pow,mul_inv_cancel₀ (harmonic_pos (Nat.succ_pos k)).ne',one_pow]
  have total := mul_le_mul_of_nonneg_right (sq _ le_rfl) (sq_nonneg ((harmonicSum (k+1))⁻¹))
  change _ ≤ harmonicSum (k+1)^2*weight k at total
  rw [norm] at total
  calc _ = ∑ i∈range (k+1), weight i*v i := by
          rw [←Fin.sum_univ_eq_sum_range]; simp only [agree]
       _ ≤ _ := h.trans (add_le_add total le_rfl)

theorem phi_triangle_scaled {n : ℕ} (hn : 0<n) (x : Vec n) :
    phi (fun i => x i^2) ≤ (1+2*Real.log (harmonicSum n))*(gauge (schurBody (mask n)) x)^2 := by
  classical
  let K := schurBody (mask n)
  have ha : Absorbent ℝ K := Threshold.schur_absorbent (mask n) ⟨0,hn⟩ (fun j =>
    if_pos (show (⟨0,hn⟩ : Fin n)≤j from Nat.zero_le j.val))
  have hc : IsCompact K := by dsimp [K]; rw [schurBody_eq_factors]; exact factors_compact _ zero_le_one zero_le_one
  have hv : Convex ℝ K := by dsimp [K]; rw [schurBody_eq_factors]; exact factors_convex .. 
  by_cases hz : x=0
  · subst x; apply phi_le; intro σ; simp
  let a := gauge K x
  have ap : 0<a := (gauge_pos ha (hc.isVonNBounded ℝ)).mpr hz
  let y := a⁻¹ • x
  have hy : y∈K := by
    rw [←hc.isClosed.closure_eq]
    apply mem_closure_of_gauge_le_one hv ha.zero_mem ha
    change gauge K (a⁻¹ • x) ≤ 1
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr ap.le)]
    change a⁻¹*a ≤ 1; rw [inv_mul_cancel₀ ap.ne']
  have bound := phi_triangle hn hy
  apply phi_le; intro σ
  have h := (le_phi (fun j => y j^2) σ).trans bound
  calc _ = (∑ i, weight i.val*y (σ i)^2)*a^2 := by
          rw [sum_mul]; apply sum_congr rfl; intro i _
          change _ = weight i.val*(a⁻¹*x (σ i))^2*a^2
          field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg a)

end Paper.Lorentz
