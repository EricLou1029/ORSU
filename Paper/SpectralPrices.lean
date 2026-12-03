import Paper.RankPrices
import Paper.Theorem10_2

/-! Spectral upper bounds for the recovery prices in Theorem 5.1 and Proposition 5.2. -/
noncomputable section
namespace Paper.SpectralRecovery
open Set ScalarPrice ExactLifts GaussianClip Threshold Real
open scoped Pointwise ENNReal
variable {n r s t m p : ℕ} {A : Endom n} {a : Fin n → ℝ} {v : Fin n → Space n}

def growth (q : ℝ) : ℝ := 1+log (log (exp 1+q))
def priceConstant : ℝ := max 12 (2*√5*√(2+(Classical.choose psi_growth)^2))

theorem growth_one_le {q : ℝ} (hq : 1≤q) : 1≤growth q := by
  have ep : 1≤log (exp 1+q) := by
    simpa only [log_exp] using log_le_log (exp_pos 1)
      (le_add_of_nonneg_right (a:=exp 1) (zero_le_one.trans hq))
  exact le_add_of_nonneg_right (log_nonneg ep)

theorem factor_le_growth {q ε : ℝ} (hq : 1≤q) :
    2*√5*√((if ε=0 then 1 else 2)+(psi q)^2) ≤ priceConstant*√(growth q) := by
  let C := Classical.choose psi_growth
  obtain ⟨cp,cb⟩ := Classical.choose_spec psi_growth
  have gg : 1≤growth q := growth_one_le hq
  have b : psi q ≤ C*√(growth q) := cb q hq
  have bp : 0≤psi q := le_min (zero_le_one.trans hq) (by positivity)
  have bs := (sq_le_sq₀ bp (bp.trans b)).mpr b
  rw [mul_pow,sq_sqrt (zero_le_one.trans gg)] at bs
  have s : √((if ε=0 then 1 else 2)+(psi q)^2) ≤ √(2+C^2)*√(growth q) := by
    rw [←sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    have z : (if ε=0 then (1:ℝ) else 2)≤2 := by split_ifs <;> norm_num
    nlinarith only [gg,z,bs]
  calc _ ≤ (2*√5)*(√(2+C^2)*√(growth q)) := mul_le_mul_of_nonneg_left s (by positivity)
       _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (sqrt_nonneg _)

def modelParameter (δ M : ℝ) (B : Mat t r) := if 0<δ ∧ 0<M ∧ 0<t then ‖schurMultiplier B‖ else 1

/-- The true fixed-rank prices have an absolute upper constant, uniform over every model
and over all rank budgets. The parameter defaults to one in all three degenerate cases. -/
theorem allNoisePrice_upper (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (hp : 0<p) :
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let q := modelParameter δ M B
    let K := covarianceClass A k δ M
    allNoisePrice m p K ≤ ENNReal.ofReal (priceConstant*√(min (min (p:ℝ) (1+log ((m:ℝ)+1))) (growth q))) := by
  intro B q K
  have twelve : 12≤priceConstant := le_max_left ..
  have rank := (covariance_prices_rank_bound (m:=m) hA hf k hd hm hp).2.1
  have pr : allNoisePrice m p K ≤ ENNReal.ofReal (priceConstant*√p) := rank.trans <| ENNReal.ofReal_le_ofReal (by
    calc _ ≤ 3*√p := mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)
         _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  have mr : allNoisePrice m p K ≤ ENNReal.ofReal (priceConstant*√(1+log ((m:ℝ)+1))) := rank.trans <| ENNReal.ofReal_le_ofReal (by
    calc _ ≤ 3*(4*√(1+log ((m:ℝ)+1))) := mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)
         _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
  have qr : allNoisePrice m p K ≤ ENNReal.ofReal (priceConstant*√(growth q)) := by
    apply iSup_le; intro O; apply iSup_le; intro T; apply iSup_le; intro ε
    have R : 0≤VectorRisk.risk K O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
    have L : 0≤VectorRisk.linearRisk K O T ε := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
    have inf {d : ℝ} {Z : Space m →L[ℝ] Space p} (hz : VectorRisk.bounds K O T ε Z d) :
        VectorRisk.linearRisk K O T ε ≤ d := csInf_le
      (show BddBelow {d | ∃ Z : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε Z d} from ⟨0,fun _ ⟨_,h⟩ => h.1⟩) ⟨Z,hz⟩
    have good (one : 1≤q) : 1≤priceConstant*√(growth q) := by
      have gr := growth_one_le one
      have root : 1≤√(growth q) := (le_sqrt (by norm_num) (zero_le_one.trans gr)).mpr (by linarith)
      exact one_le_mul_of_one_le_of_one_le (by linarith) root
    by_cases valid : 0<δ ∧ 0<M ∧ 0<t
    · have eq : q=‖schurMultiplier B‖ := if_pos valid
      let j₀ : Fin t := ⟨0,valid.2.2⟩
      obtain ⟨i₀,iz⟩ : ∃ i, idx (.inl i)=k := by
        obtain ⟨u,hu⟩ := idx.surjective k
        rcases u with i|j
        · exact ⟨i,hu⟩
        · exact False.elim ((ht j).ne hu.symm)
      have one : 1≤q := eq ▸ one_le_multiplier B i₀ (fun j => by
        change _/(_+(a (idx (.inl i₀))-a k))=1
        rw [iz,sub_self,add_zero,div_self]
        linarith [(deep (ι j)).mp (mem_range_self j),valid.1]) j₀
      obtain ⟨Z,_,bound,le⟩ := corollary_10_2 hA hf k idx hh ht valid.1 valid.2.1 ε.property ι deep j₀ O T
      apply (quotient_le_iff L R (good one)).mpr
      apply ((inf bound).trans le).trans
      rw [←eq]
      exact mul_le_mul_of_nonneg_right (factor_le_growth one) R
    · have eq : q=1 := if_neg valid
      have deg : M=0 ∨ δ=0 ∨ ∀ i, a k-2*δ≤a i := by
        by_cases hz : M=0
        · exact .inl hz
        by_cases dz : δ=0
        · exact .inr (.inl dz)
        have empty : ¬0<t := fun ht => valid ⟨lt_of_le_of_ne hd (Ne.symm dz),lt_of_le_of_ne hm (Ne.symm hz),ht⟩
        refine .inr (.inr (fun i => ?_))
        obtain ⟨u,rfl⟩ := idx.surjective i
        rcases u with i|j
        · linarith [hf.2.1 (hh i)]
        · by_contra! bad
          obtain ⟨i,_⟩ := (deep j).mpr bad
          exact empty (Nat.zero_lt_of_lt i.isLt)
      obtain ⟨Z,hZ⟩ := Codimension.degenerate_linear_decoder hA hf k hd hm ε.property deg O T
      have b := good (ge_of_eq eq)
      exact (quotient_le_iff L R b).mpr ((inf hZ).trans (le_mul_of_one_le_left R b))
  rcases le_total (p:ℝ) (1+log ((m:ℝ)+1)) with h|h
  · rw [min_eq_left h]
    rcases le_total (p:ℝ) (growth q) with l|l
    · rwa [min_eq_left l]
    · rwa [min_eq_right l]
  · rw [min_eq_right h]
    rcases le_total (1+log ((m:ℝ)+1)) (growth q) with l|l
    · rwa [min_eq_left l]
    · rwa [min_eq_right l]
/-- Rank-free upper estimate in Proposition 5.2. The same bound applies to each
experiment with fixed observation rank by the defining supremum. -/
theorem rankFreePrice_upper (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M : ℝ} (hd : 0≤δ) (hm : 0≤M) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (hp : 0<p) :
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let q := modelParameter δ M B
    let K := covarianceClass A k δ M
    (⨆ m : ℕ, allNoisePrice m p K) ≤ ENNReal.ofReal (priceConstant*√(min (p:ℝ) (growth q))) := by
  intro B q K
  apply iSup_le; intro m
  apply (allNoisePrice_upper (m:=m) hA hf k idx hh ht hd hm ι deep hp).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (show 0≤priceConstant from (by norm_num : (0:ℝ)≤12).trans (le_max_left ..))
  exact sqrt_le_sqrt (min_le_min (min_le_left ..) le_rfl)

theorem linearRisk_spectral_rankFree (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ j, k < idx (.inr j))
    {δ M ε : ℝ} (hd : 0≤δ) (hm : 0≤M) (he : 0≤ε) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ) (hp : 0<p)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let q := modelParameter δ M B
    let K := covarianceClass A k δ M
    VectorRisk.linearRisk K O T ε ≤ (priceConstant*√(min (p:ℝ) (growth q)))*VectorRisk.risk K O T ε := by
  intro B q K
  have qr : 0≤q := by dsimp only [q,modelParameter]; split_ifs <;> positivity
  have eq : 1≤log (exp 1+q) := by
    simpa only [Real.log_exp] using Real.log_le_log (exp_pos 1) (le_add_of_nonneg_right (a:=exp 1) qr)
  have gg : 1≤growth q := le_add_of_nonneg_right (log_nonneg eq)
  have mp : (1:ℝ)≤min (p:ℝ) (growth q) := le_min (by exact_mod_cast hp) gg
  have b : 1≤priceConstant*√(min (p:ℝ) (growth q)) := one_le_mul_of_one_le_of_one_le
    ((by norm_num : (1:ℝ)≤12).trans (le_max_left ..))
    ((Real.le_sqrt (by norm_num) (zero_le_one.trans mp)).mpr (by linarith))
  have L : 0≤VectorRisk.linearRisk K O T ε := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
  have R : 0≤VectorRisk.risk K O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  apply (quotient_le_iff L R b).mp
  apply le_trans _ (rankFreePrice_upper hA hf k idx hh ht hd hm ι deep hp)
  apply le_iSup_of_le m
  unfold allNoisePrice
  apply le_iSup_of_le O; apply le_iSup_of_le T; apply le_iSup_of_le (⟨ε,he⟩:NNReal); exact le_rfl
end Paper.SpectralRecovery
