import Paper.SpectralPrices
import Paper.UniformComparison
import Paper.JointOuter
import Paper.SharpExtension

/-! The three simultaneous bounds for the original fixed experiment in §10. -/
noncomputable section
namespace Paper.SpectralRecovery
open Set ScalarPrice Real ExactLifts Threshold GaussianClip
variable {n r s t m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem three_recovery_bounds (hA : A.IsPositive) (hf : OrderedFrame A v a) (k : Fin n)
    (idx : Fin r ⊕ Fin s ≃ Fin n) (hh : ∀ i, idx (.inl i)≤k) (ht : ∀ i, k < idx (.inr i))
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (he : 0≤ε) (hp : 0<p) (ι : Fin t ↪ Fin s)
    (deep : ∀ j, j∈range ι ↔ a (idx (.inr j))<a k-2*δ)
    (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] Space p) :
    let B := cauchy (fun j => a k-a (idx (.inr (ι j)))) (fun i => a (idx (.inl i))-a k)
    let q := modelParameter δ M B
    let K := covarianceClass A k δ M
    let c := 2+2*ellipsoidBeta a k δ/sqrt 3
    VectorRisk.linearRisk K O T ε ≤ min (min c (3*sphericalConstant p)) (2*sqrt 5*sqrt (2+(psi q)^2))*
      VectorRisk.risk K O T ε := by
  intro B q K c
  let R := VectorRisk.risk K O T ε
  let L := VectorRisk.linearRisk K O T ε
  have nn : 0≤R := Real.sInf_nonneg fun _ ⟨_,_,h⟩ => h.1
  have upper {f : Space m →L[ℝ] Space p} {z : ℝ} (h : VectorRisk.bounds K O T ε f z) : L≤z :=
    csInf_le (show BddBelow {w | ∃ f : Space m →L[ℝ] Space p, VectorRisk.bounds K O T ε f w} from
      ⟨0,fun _ ⟨_,h⟩ => h.1⟩) ⟨f,h⟩
  obtain ⟨_,_,_,_,_,_,f,_,ell⟩ := uniform_recovery_comparison hA hf k hd hm he O T
  have first : L≤c*R := upper ell
  obtain ⟨C,_,_,_,_,_,_,_,_,_,comp⟩ := JointOuter.joint_outer_scalar hA hf k hd.le hm.le
  have second : L≤3*sphericalConstant p*R := by
    apply VectorRisk.linearRisk_le_spherical_of_scalar_comparison hp covarianceClass_compact
      ⟨0,zero_mem_covarianceClass hA hd.le hm.le⟩ (fun _ hx => covarianceClass_neg hx) O T he
    intro u
    obtain ⟨kC,cK,_⟩ := comp m O u ε he
    apply (kC.trans cK).trans
    exact mul_le_mul_of_nonneg_left (VectorRisk.risk_mono covarianceClass_compact
      (Subset.rfl (s:=K)) O u (show ε/3≤ε by linarith)) (by norm_num)
  have third : L≤2*sqrt 5*sqrt (2+(psi q)^2)*R := by
    by_cases rows : 0<t
    · have eq : q=‖schurMultiplier B‖ := if_pos ⟨hd,hm,rows⟩
      obtain ⟨f,_,b,le⟩ := corollary_10_2 hA hf k idx hh ht hd hm he ι deep ⟨0,rows⟩ O T
      apply ((upper b).trans le).trans
      rw [eq]
      apply mul_le_mul_of_nonneg_right _ nn
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sqrt_le_sqrt
      split <;> linarith
    · have empty (i : Fin n) : a k-2*δ≤a i := by
        obtain ⟨u,rfl⟩ := idx.surjective i
        rcases u with j|j
        · linarith [hf.2.1 (hh j)]
        · by_contra! h
          obtain ⟨w,_⟩ := (deep j).mpr h
          exact rows (Nat.zero_lt_of_lt w.isLt)
      obtain ⟨f,hf⟩ := Codimension.degenerate_linear_decoder hA hf k hd.le hm.le he (.inr (.inr empty)) O T
      apply (upper hf).trans
      apply le_mul_of_one_le_left nn
      have root : 1≤sqrt (2+(psi q)^2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (psi q)])
      exact one_le_mul_of_one_le_of_one_le (by nlinarith [sqrt_nonneg 5,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]) root
  change L≤min (min c (3*sphericalConstant p)) _*R
  rw [min_mul_of_nonneg _ _ nn,min_mul_of_nonneg _ _ nn]
  exact le_min (le_min first second) third
end Paper.SpectralRecovery
