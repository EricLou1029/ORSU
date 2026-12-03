import Paper.JointLoss
import Paper.Ellipsoid
import Paper.GapSharpness
import Paper.SylvesterDimension

set_option autoImplicit false
noncomputable section
open Paper ScalarPrice Set Real
open scoped RealInnerProductSpace
namespace FreshEarly
variable {n m p : ℕ}

theorem loss (g : Fin (n+1) → ℝ) (δ M L ε : ℝ) (hd : 0<δ) (hm : 0<M)
    (hg : StrictMono g) (first : δ≤g 0) (last : g (Fin.last n)+δ≤L) (he : 0≤ε) :
    let E := 1 + ∑ i : Fin n, (1-(g i.castSucc/g i.succ)^2)
    let A := JointLoss.nominal L (L-δ) g
    let R := fun K => risk K (JointLoss.observation _) (JointLoss.target g) ε
    R (covarianceClass A 0 δ M)=M*δ*√E ∧ R (JointLoss.relaxed g M δ)=M*δ*E ∧
      R (JointLoss.relative g M δ)=M*δ*E := by
  intro E A R
  have h := JointLoss.loss_of_joint_information g hm hd first hg last he
  have hpos (i : Fin (n+1)) := hd.trans_le (first.trans (hg.monotone (Fin.zero_le i)))
  simpa only [JointLoss.energy_eq g hpos hg.monotone] using h

theorem dual (Q B : Endom n) (T : Space n →L[ℝ] Space p) (η ε : ℝ)
    (hQ : Q.IsPositive) (hB : B.IsPositive) (pd : ∀ x : Space n, x≠0 → 0<⟪x,Q x⟫+⟪x,B x⟫) :
    let feasible := {x : Space n | ⟪x,Q x⟫≤η^2 ∧ ⟪x,B x⟫≤ε^2}
    let costs := {z : ℝ | ∃ a b : ℝ, 0≤a ∧ 0≤b ∧
      (a • Q+b • B-T.adjoint.comp T).IsPositive ∧ a*η^2+b*ε^2=z}
    IsGreatest ((fun x => ‖T x‖^2) '' feasible) (sInf costs) ∧
      (0<η → 0<ε → sInf costs ∈ costs) := by
  intro F C
  obtain ⟨h,_,_,up,eq,lo⟩ := Quadratic.two_quadratic_duality Q B T hQ hB pd η ε
  exact ⟨eq ▸ up,fun hp he => eq ▸ (lo hp he).1⟩

theorem exact_ellipsoid (W : Endom n) (T : Space n →L[ℝ] Space p) (O : Space n →L[ℝ] Space m)
    (R ε : ℝ) (hW : W.IsPositive) (pd : ∀ x : Space n, x≠0 → 0<⟪x,W x⟫)
    (hr : 0<R) (he : 0≤ε) :
    let K := {x : Space n | ⟪x,W x⟫≤R^2}
    let err := VectorRisk.risk K O T ε
    IsGreatest ((fun x => ‖T x‖^2) '' {x | x∈K ∧ ‖O x‖≤ε}) (err^2) ∧
    err^2=sInf (Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε) ∧
    (0<ε → ∃ a b : ℝ, 0≤a ∧ 0≤b ∧ (a • W+b • O.adjoint.comp O-T.adjoint.comp T).IsPositive ∧
      IsLeast (Quadratic.operatorDualCosts W (O.adjoint.comp O) T R ε) (a*R^2+b*ε^2) ∧
      ∀ x∈K, ∀ e : Space m, ‖e‖≤ε →
      ‖Ellipsoid.quadraticDecoder (a • W) O T b (O x + e)-T x‖≤err) := by
  intro K err
  obtain ⟨maxim,infim⟩ := Ellipsoid.ellipsoid_risk_squared W O T hW pd hr he
  refine ⟨maxim,infim,?_⟩
  intro hpos
  obtain ⟨a,b,ha,hb,dom,least,bound⟩ := Ellipsoid.positive_noise_decoder W O T hW pd hr hpos
  exact ⟨a,b,ha,hb,dom,least,bound.2⟩

theorem compression (B : Endom n) (u : Space n) (cap : ℝ)
    (p : B.IsPositive) (hi : (cap • ContinuousLinearMap.id ℝ _ - B).IsPositive) (unit : ‖u‖=1) :
    ∃ J : Endom n, J.IsPositive ∧ (cap • ContinuousLinearMap.id ℝ _ - J).IsPositive ∧
       J u=0 ∧ ‖J-B‖≤(2/√3)*‖B u‖ := PaperGeometry.capped_compression B cap u p hi unit

theorem pairs (A : Endom n) (k : Fin n) (v : Fin n → Space n) (a : Fin n → ℝ)
    (ha : A.IsPositive) (hf : OrderedFrame A v a) (δ M : ℝ) (hd : 0<δ) (z : Space n)
    (h : 2*‖z‖ + (2/(√3*δ))*‖spectralDeficit v a k z‖ ≤ M) :
    ∃ x∈covarianceClass A k δ M, ∃ y∈covarianceClass A k δ M, z=(2:ℝ)⁻¹ • (x-y) :=
  realizable_differences ha hf k hd z h

theorem sylvester (G : Endom (n+1)) (H : Endom m) (hg : G.IsPositive)
    (pd : ∀ x : Space (n+1), x≠0 → 0<⟪x,G x⟫) (hh : H.IsPositive)
    (X F : Space m →L[ℝ] Space (n+1)) (e : G.comp X + X.comp H=F) :
    let g := hg.isSymmetric.eigenvalues finrank_euclideanSpace_fin
    ‖G.comp X‖≤Sylvester.beta (min (n+1) m)*‖F‖ ∧
      ‖G.comp X‖≤(1+Real.log (g 0 / g (Fin.last n))/4)*‖F‖ :=
  ⟨Sylvester.weighted_sylvester_dimension G H hg pd hh X F e,
    Sylvester.weighted_sylvester_spread G H hg pd hh X F e⟩

#print axioms loss
#print axioms dual
#print axioms exact_ellipsoid
#print axioms compression
#print axioms pairs
#print axioms sylvester
end FreshEarly
