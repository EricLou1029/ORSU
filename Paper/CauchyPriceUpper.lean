import Paper.CauchyCoordinateBounds
import Paper.RankPrices
import Paper.SharpExtension

/-! Recovery prices of Cauchy bodies, upper estimates and exact scalar equality. -/
noncomputable section
namespace Paper
open ScalarPrice Set ExactLifts Moment SpectralRecovery GaussianClip
open scoped NNReal ENNReal Pointwise
variable {s r p m : ℕ}

def targetNoiselessPrice (p : ℕ) (K : Set (Space s)) : ℝ≥0∞ := ⨆ m : ℕ, noiselessPrice m p K
def targetAllNoisePrice (p : ℕ) (K : Set (Space s)) : ℝ≥0∞ := ⨆ m : ℕ, allNoisePrice m p K

theorem targetNoiselessPrice_le_all (K : Set (Space s)) : targetNoiselessPrice p K ≤ targetAllNoisePrice p K :=
  iSup_mono (fun _ => noiselessPrice_le_allNoisePrice K)

theorem one_le_targetNoiselessPrice {K : Set (Space s)} (hc : IsCompact K) (hn : K.Nonempty)
    (sy : ∀ x∈K,-x∈K) : 1≤targetNoiselessPrice p K := by
  have h := (zero_observation_prices (p:=p) K hc hn sy (ε:=0) le_rfl).1
  rw [←h]; exact le_iSup (fun m => noiselessPrice m p K) 0



theorem cauchy_risk_bound (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (O : Space s →L[ℝ] Space m) (T : Space s →L[ℝ] Space p)
    {ε : ℝ} (he : 0≤ε) :
    let B := Threshold.cauchy g a
    let K := schurPrior B
    VectorRisk.linearRisk K O T ε ≤ min (Real.sqrt p)
      (Real.sqrt ((if ε=0 then 1 else 2)+(psi ‖Threshold.schurMultiplier B‖)^2))*VectorRisk.risk K O T ε := by
  intro B K
  have ones (j) : B j i₀=1 := by simp [B,Threshold.cauchy,hz,(hg j).ne']
  obtain ⟨hc,cv,sy,ne,so,sq⟩ := schurPrior_geometry B i₀ ones
  have hn : K.Nonempty := ne.mono interior_subset
  have Rpos : 0≤VectorRisk.risk K O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  have diff (x) (hx : x∈K) : x∈halfDiff K := by refine ⟨x,hx,-x,sy x hx,?_⟩; module
  rw [min_mul_of_nonneg _ _ Rpos]
  apply le_min
  · have h := VectorRisk.kernelNorm_le_of_scalar_comparison hc hn sy O T he (κ:=1) zero_le_one (fun t => by
      rw [one_mul, (VectorRisk.scalarRisk_hull_max hc hn sy O t he).2,cv.convexHull_eq])
    exact (VectorRisk.linearRisk_le_sqrt_dimension hc hn sy O T he).trans
      (mul_le_mul_of_nonneg_left (by simpa using h) (Real.sqrt_nonneg p))
  · have cubes := (CubeRecovery.cauchy_ball_cube g a hg ha i₀ hz).2
    let J := ContinuousLinearMap.id ℝ (Space s)
    let M := Real.sqrt s
    have hm : 0<M := Real.sqrt_pos.mpr (by exact_mod_cast ((Nat.zero_le _).trans_lt j₀.isLt))
    have eq : {x : Space s | ‖x‖≤M ∧ J x∈K}=K := by
      ext x
      refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
      exact CubeRecovery.cube_euclidean_radius (cubes hx)
    obtain ⟨_,pos,zero,cmp⟩ := theorem_10_1 J O T hc cv sy ne so sq hm he
    let opt := primalOpt J O T (Target.coordinateSquares K) M ε
    have lin : VectorRisk.linearRisk K O T ε ≤ Real.sqrt opt := by
      apply csInf_le (show BddBelow {b | ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε L b} from ⟨0,fun _ ⟨_,h⟩ => h.1⟩)
      by_cases hh : ε=0
      · obtain ⟨_,h,d⟩ := zero hh
        obtain ⟨w,hw,ev⟩ := h.1
        exact ⟨_,eq ▸ d w hw ev⟩
      · obtain ⟨h,d⟩ := pos (lt_of_le_of_ne he (Ne.symm hh))
        obtain ⟨w,hw,ev⟩ := h.1
        exact ⟨_,eq ▸ d w hw ev⟩
    apply lin.trans
    have out : convexHull ℝ K⊆{x : Space s | ‖x‖≤M ∧ J x∈K} := by rw [eq,cv.convexHull_eq]
    have inn : {x : Space s | ‖x‖≤M ∧ J x∈K} ⊆ (1:ℝ) • halfDiff K := by
      rw [eq,one_smul]; exact diff
    simpa using cmp K 1 _ hc hn le_rfl (schurPrior_gaussian g a hg ha j₀ i₀ hz) out inn

theorem cauchy_price_upper_explicit (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) (hp : 0<p) :
    let B := Threshold.cauchy g a
    targetAllNoisePrice p (schurPrior B) ≤ ENNReal.ofReal (min (Real.sqrt p) (Real.sqrt (2+(psi ‖Threshold.schurMultiplier B‖)^2))) := by
  intro B
  have h₁ : 1≤Real.sqrt p := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast hp)
  have h₂ : 1≤Real.sqrt (2+(psi ‖Threshold.schurMultiplier B‖)^2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (psi ‖Threshold.schurMultiplier B‖)])
  apply iSup_le; intro m; apply iSup_le; intro O; apply iSup_le; intro T; apply iSup_le; intro ε
  have lpos : 0≤VectorRisk.linearRisk (schurPrior B) O T ε := Real.sInf_nonneg (fun _ ⟨_,h⟩ => h.1)
  have rpos : 0≤VectorRisk.risk (schurPrior B) O T ε := Real.sInf_nonneg (fun _ ⟨_,_,h⟩ => h.1)
  apply (quotient_le_iff lpos rpos (le_min h₁ h₂)).mpr
  apply (cauchy_risk_bound g a hg ha j₀ i₀ hz O T ε.property).trans
  apply mul_le_mul_of_nonneg_right _ rpos
  apply min_le_min le_rfl (Real.sqrt_le_sqrt (add_le_add_left _ _))
  split_ifs <;> norm_num

theorem cauchy_scalar_prices (g : Vec s) (a : Vec r) (hg : ∀ j,0<g j) (ha : ∀ i,0≤a i)
    (j₀ : Fin s) (i₀ : Fin r) (hz : a i₀=0) :
    let K := schurPrior (Threshold.cauchy g a)
    targetNoiselessPrice 1 K=1 ∧ targetAllNoisePrice 1 K=1 := by
  intro K
  have h := cauchy_price_upper_explicit g a hg ha j₀ i₀ hz (by decide : 0<1)
  obtain ⟨hc,_,sy,ne,_⟩ := schurPrior_geometry (Threshold.cauchy g a) i₀ (fun j => by simp [Threshold.cauchy,hz,(hg j).ne'])
  have l := one_le_targetNoiselessPrice (p:=1) hc (ne.mono interior_subset) sy
  have u : targetAllNoisePrice 1 K≤1 := h.trans (by simp)
  have n := targetNoiselessPrice_le_all (p:=1) K
  exact ⟨le_antisymm (n.trans u) l,le_antisymm u (l.trans n)⟩

end Paper
