import Paper.JointOuterLifts

/-! Geometry of the simultaneous tail factor set. -/
noncomputable section
namespace Paper.JointOuter
open ExactLifts Matrix Set
open scoped MatrixOrder
variable {r s : ℕ}

private theorem budget_mix {W V : Mat s r} {u v : Vec r} {ρ a b : ℝ}
    (hw : rowBudget W ρ u) (hv : rowBudget V ρ v)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    rowBudget (a • W+b • V) ρ (fun i => a*u i+b*v i) := by
  intro x
  have mix (q t : ℝ) : (a*q+b*t)^2≤a*q^2+b*t^2 := by
    have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (q-t))
    rw [show b=1-a by linarith] at h ⊢; nlinarith
  simp only [add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑ j, (a*((W*ᵥx) j)^2 + b*((V*ᵥx) j)^2) := Finset.sum_le_sum (fun j _ => mix _ _)
    _ ≤ a*(ρ^2*∑ i, u i*(x i)^2)+b*(ρ^2*∑ i, v i*(x i)^2) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hw x) ha) (mul_le_mul_of_nonneg_left (hv x) hb)
    _ = _ := by
      simp only [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring

theorem tailFactors_convex (G : Mat s r) (ρ M : ℝ) : Convex ℝ (tailFactors G ρ M) := by
  rintro x hx y hy a b ha hb hab
  obtain ⟨u,hu,hu',W,hw,hg,he⟩ := (tailFactors_iff_rows _ _ _ _).mp hx
  obtain ⟨q,hq,hq',V,hv,hr,hf⟩ := (tailFactors_iff_rows _ _ _ _).mp hy
  apply (tailFactors_iff_rows _ _ _ _).mpr
  have eq : residual G (a • W + b • V) = a • residual G W + b • residual G V := by
    ext j i; change G j i*(a*W j i+b*V j i)=a*(G j i*W j i)+b*(G j i*V j i); ring
  refine ⟨fun i => a*u i+b*q i,fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hq i)),?_,
    a • W+b • V,budget_mix hw hv ha hb hab,eq ▸ budget_mix hg hr ha hb hab,?_⟩
  · rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hu' ha,mul_le_mul_of_nonneg_left hq' hb]
  · rw [add_mulVec,smul_mulVec,smul_mulVec,he,hf]

theorem tailFactors_solid (G : Mat s r) (ρ M : ℝ) {x : Vec s} (hx : x∈tailFactors G ρ M)
    {y : Vec s} (h : ∀ j,|y j| ≤ |x j|) : y∈tailFactors G ρ M := by
  have iff (z) := (tailFactors_iff_rows G ρ M z).trans (tailRows_iff_square G ρ M z)
  obtain ⟨u,hu,hs,Q,hQ,ha,hb,hx'⟩ := (iff _).mp hx
  apply (iff _).mpr
  refine ⟨u,hu,hs,Q,hQ,ha,hb,fun j => le_trans ?_ (hx' j)⟩
  simpa using pow_le_pow_left₀ (abs_nonneg _) (h j) 2

theorem tailFactors_squares (G : Mat s r) (ρ M : ℝ) :
    Convex ℝ ((fun z : Vec s => fun j => (z j)^2) '' tailFactors G ρ M) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  let z := fun j => Real.sqrt (a*(x j)^2+b*(y j)^2)
  have zs (j) : (z j)^2=a*(x j)^2+b*(y j)^2 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)))
  refine ⟨z,?_,funext zs⟩
  have iff (p) := (tailFactors_iff_rows G ρ M p).trans (tailRows_iff_square G ρ M p)
  obtain ⟨u,hu,hu',Q,hQ,hq,hq',he⟩ := (iff _).mp hx
  obtain ⟨k,hk,hk',R,hR,hr,hr',hf⟩ := (iff _).mp hy
  let V := fun j => a • Q j + b • R j
  let h := fun i => a*u i+b*k i
  have hV (j) : (V j).PosSemidef := ((hQ j).smul ha).add ((hR j).smul hb)
  have qu (j) (p) : quad (V j) p = a*quad (Q j) p+b*quad (R j) p := by
    simp [V,quad,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have di : diagonal h = a • diagonal u + b • diagonal k := by
    rw [←diagonal_smul,←diagonal_smul,←diagonal_add]; rfl
  have hb1 : diagonal h-∑ j,V j = a • (diagonal u-∑ j,Q j)+b • (diagonal k-∑ j,R j) := by
    rw [di,smul_sub,smul_sub,Finset.smul_sum,Finset.smul_sum]
    dsimp only [V]; rw [Finset.sum_add_distrib]; abel
  have cj (j) : conjugateRow (G j) (V j)=a • conjugateRow (G j) (Q j)+b • conjugateRow (G j) (R j) := by
    simp [V,conjugateRow,Matrix.mul_add,Matrix.add_mul]
  have hb2 : ρ^2 • diagonal h-∑ j,conjugateRow (G j) (V j) =
      a • (ρ^2 • diagonal u-∑ j,conjugateRow (G j) (Q j))+
      b • (ρ^2 • diagonal k-∑ j,conjugateRow (G j) (R j)) := by
    simp only [di,cj,Finset.sum_add_distrib,smul_add,smul_sub,Finset.smul_sum]
    rw [smul_comm (ρ^2) a,smul_comm (ρ^2) b]; abel
  apply (iff _).mpr
  refine ⟨h,fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hk i)),?_,V,hV,
    hb1 ▸ (hq.smul ha).add (hr.smul hb),hb2 ▸ (hq'.smul ha).add (hr'.smul hb),fun j => ?_⟩
  · dsimp [h]; rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hu' ha,mul_le_mul_of_nonneg_left hk' hb]
  · rw [zs,qu]; exact add_le_add (mul_le_mul_of_nonneg_left (he j) ha) (mul_le_mul_of_nonneg_left (hf j) hb)

theorem tailFactors_compact (G : Mat s r) (ρ M : ℝ) (hM : 0≤M) : IsCompact (tailFactors G ρ M) := by
  classical
  let K : Set (Mat s r) := {X | contraction X 1 ∧ contraction (residual G X) ρ}
  let V : Set (Vec r) := {c | ∑ i, (c i)^2 ≤ M^2}
  have closedI (g : Mat s r) (b : ℝ) : IsClosed {X : Mat s r | contraction (residual g X) b} := by
    change IsClosed {Y : Mat s r | ∀ x : Vec r, ∑ j, ((residual g Y*ᵥx) j)^2 ≤ b^2 * ∑ i, (x i)^2}
    rw [Set.ofPred_forall]; apply isClosed_iInter; intro x
    apply isClosed_le _ continuous_const
    simp only [residual,mulVec,dotProduct,hadamard_apply]; fun_prop
  have kclosed : IsClosed K := by
    let J : Mat s r := fun _ _ => 1
    have eq (X : Mat s r) : residual J X = X := by ext j i; change 1*X j i=X j i; simp
    have hi := closedI J 1; simp_rw [eq] at hi
    exact hi.inter (closedI G ρ)
  have kc : IsCompact K := by
    apply (isCompact_univ_pi (fun _ : Fin s => isCompact_univ_pi (fun _ : Fin r => isCompact_Icc (a:= (-1:ℝ)) (b:=1)))).of_isClosed_subset kclosed
    intro X h j _ i _
    have bound := h.1 (Pi.single i 1)
    have unit : (∑ k, ((Pi.single i (1:ℝ) : Vec r) k)^2)=1 := by
      rw [Finset.sum_eq_single i (by intro k _ hi; simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
    rw [unit,one_pow,mul_one] at bound
    have hi := (Finset.single_le_sum (f:=fun k => ((X*ᵥPi.single i 1) k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans bound
    have eq : (X*ᵥPi.single i 1) j = X j i := by
      change (∑ k, X j k*((Pi.single i (1:ℝ) : Vec r) k))=_
      rw [Finset.sum_eq_single i (by intro k _ hi; simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
    rw [eq] at hi; exact ⟨by nlinarith,by nlinarith⟩
  have vc : IsCompact V := by
    apply (isCompact_univ_pi (fun _ : Fin r => isCompact_Icc (a:= -M) (b:=M))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const)
    intro c hc i _
    have e := (Finset.single_le_sum (f:=fun k => (c k)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans hc
    exact ⟨by nlinarith,by nlinarith⟩
  let T := fun p : Mat s r × Vec r => p.1 *ᵥ p.2
  have eq : tailFactors G ρ M = T '' (K ×ˢ V) := by
    ext z; constructor
    · rintro ⟨X,d,hX,hG,hd,he⟩; exact ⟨(X,d),⟨⟨hX,hG⟩,hd⟩,he⟩
    · rintro ⟨⟨X,d⟩,⟨⟨hX,hG⟩,hd⟩,rfl⟩; exact ⟨X,d,hX,hG,hd,rfl⟩
  rw [eq]
  exact (kc.prod vc).image (by dsimp [T,mulVec,dotProduct]; fun_prop)

end Paper.JointOuter
