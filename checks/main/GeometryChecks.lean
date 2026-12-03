import Paper.TargetSelectionTransfer
import Paper.FullState
import Paper.ScalarGain
import Paper.JointLoss
import Paper.SylvesterDimension

set_option autoImplicit false
noncomputable section
namespace FreshEarly
open Paper ScalarPrice Set
open scoped RealInnerProductSpace Pointwise
variable {n m p : ℕ} {A : Endom n} {v : Fin n → Space n} {a : Fin n → ℝ}

theorem geom (k : Fin n) (pos : A.IsPositive) (basis : OrderedFrame A v a)
    {δ M ε : ℝ} (hd : 0<δ) (hm : 0<M) (he : 0≤ε) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space p) :
    let b := ellipsoidBeta a k δ
    let c := 2+2*b/Real.sqrt 3
    let S := recoveryEllipsoid (spectralDeficit v a k) b δ M
    let K := covarianceClass A k δ M
    (∀ x ∈ S, ∃ u∈K, ∃ w∈K, c⁻¹ • x = (2:ℝ)⁻¹ • (u-w)) ∧
    halfDiff K ⊆ S ∧ K ⊆ S ∧
    c⁻¹ * VectorRisk.risk S O T (c*ε) ≤ VectorRisk.risk K O T ε ∧
    VectorRisk.risk K O T ε ≤ VectorRisk.risk S O T ε ∧
    ∃ L : Space m →L[ℝ] Space p, VectorRisk.bounds S O T ε L (VectorRisk.risk S O T ε) ∧
      ∀ x∈K, ∀ e : Space m, ‖e‖≤ε → ‖L (O x+e)-T x‖≤c*VectorRisk.risk K O T ε := by
  intro b c S K
  obtain ⟨inn,half,inc,lo,hi,_,L,ell,actual⟩ := uniform_recovery_comparison pos basis k hd hm he O T
  refine ⟨?_,half,inc,lo,hi,L,ell,actual.2⟩
  intro x hx
  obtain ⟨u,hu,w,hw,e⟩ := inn x hx
  exact ⟨u,hu,w,hw,e⟩

theorem strict_scalar (K : Set (Space n)) (O : Space n →L[ℝ] Space m) (T : Space n →L[ℝ] ℝ)
    {ε : ℝ} (kc : IsCompact K) (kn : K.Nonempty) (s : -K=K) (he : 0≤ε) :
    let S := O '' {x | x∈K ∧ T x=sSup (T '' K)}
    (risk K O T ε < risk K (0 : Space n →L[ℝ] Space m) T 0 ↔ 2*ε < setDistance S (-S)) ∧
    (linearRisk K O T ε < risk K (0 : Space n →L[ℝ] Space m) T 0 ↔
      2*ε < setDistance (convexHull ℝ S) (-(convexHull ℝ S))) := by
  exact scalar_strict_gain O T kc kn (fun x hx => s ▸ (show -x∈-K by simpa using hx)) he

theorem full_gain (k : Fin n) {M δ ε : ℝ} (pos : A.IsPositive) (hM : 0<M)
    (hd : 0≤δ) (he : 0≤ε) (O : Space n →L[ℝ] Space m) :
    let K := covarianceClass A k δ M
    let I := ContinuousLinearMap.id ℝ (Space n)
    (VectorRisk.risk K O I ε<M ↔ VectorRisk.linearRisk K O I ε<M) ∧
    (VectorRisk.linearRisk K O I ε<M ↔
      ε<M*sInf ((fun u : Space n => ‖O u‖) '' {u | ‖u‖=1 ∧ M • u∈K})) :=
  covariance_noise_threshold A k O pos hd hM he

open Paper.Target
theorem any_selected (k r : Fin n) {δ M ε θ : ℝ} (ha : A.IsPositive) (frame : OrderedFrame A v a)
    (hd : 0<δ) (hm : 0<M) (he : 0<ε) (O : Space n →L[ℝ] Space m) :
    let B := ellipsoidBeta a r δ
    let W := recoveryWeight (spectralDeficit v a r) B δ
    let R := recoveryRadius B M
    let hp := recoveryWeight_positive (spectralDeficit v a r) (ellipsoidBeta_pos a r δ).le
    let K := covarianceClass A r δ M
    let S := recoveryEllipsoid (spectralDeficit v a r) B δ M
    let C := 2+2*B/Real.sqrt 3
    let f := pencilEigenvalue W O hp R ε k
    θ∈Icc (0:ℝ) 1 → IsMaxOn f (Icc 0 1) θ →
    ∀ w : Fin n → Space n, ∀ hf : OrderedFrame (pencil W O R ε θ) w
      (fun i => pencilEigenvalue W O hp R ε i θ),
    let U := leadingColumns hf.1 k
    let value := fun (X : Set (Space n)) (P : Space (k.val+1) →ₗᵢ[ℝ] Space n) =>
      VectorRisk.risk X O P.toContinuousLinearMap.adjoint ε
    (value S U)^2=(f θ)⁻¹ ∧ value K U≤value S U ∧ value S U≤C*sInf (range (value K)) := by
  intro B W R hp K S C f ht peak w hf U value
  have wb := (ellipsoidBeta_pos a r δ).le
  have pd (x : Space n) (nx : x≠0) : 0<⟪x,W x⟫ := recoveryWeight_definite _ wb nx
  have hr : 0<R := mul_pos hm (Real.sqrt_pos.mpr (by dsimp [B]; positivity))
  obtain ⟨_,val,least⟩ := selection_positive W O hp pd hr he k ht peak hf
  have seteq : S = {x | ⟪x,W x⟫≤R^2} := recoveryEllipsoid_eq_sublevel _ wb
  have hval : (value S U)^2=(f θ)⁻¹ := seteq ▸ val
  have hleast : IsLeast (range (fun Q => (value S Q)^2)) ((f θ)⁻¹) := seteq ▸ least
  exact ⟨hval,selection_transfer ha frame r k hd hm he.le O U (hval ▸ hleast)⟩

#print axioms geom
#print axioms strict_scalar
#print axioms full_gain
#print axioms any_selected
#check @Paper.JointLoss.loss_of_joint_information
#check @Paper.JointLoss.geometric_loss_ratio
#check @Paper.Quadratic.two_quadratic_duality
#check @Paper.Ellipsoid.ellipsoid_risk_squared
#check @Paper.Ellipsoid.optimal_rule_of_minimizing_pair
#check @Paper.Ellipsoid.zero_noise_decoder
#check @PaperGeometry.capped_compression
#check @PaperGeometry.capped_top_completion
#check @Paper.realizable_differences
#check @Paper.Sylvester.weighted_sylvester_dimension
#check @Paper.Sylvester.weighted_sylvester_spread
#check @Paper.Target.selection_noiseless
end FreshEarly
