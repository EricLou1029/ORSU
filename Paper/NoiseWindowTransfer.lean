import Paper.Theorem10_2

/-! Positive-noise transfer from the retained coordinates to the full experiment in §12. -/
noncomputable section
namespace Paper.NoiseWindow
open Set ScalarPrice VectorRisk Target Moment
open scoped Pointwise
variable {n m p t : ℕ}

/-- A reflected state and the original state give the error caused by the omitted tail. -/
theorem tail_target {K : Set (Space n)} (hc : IsCompact K) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space p) (P : Endom n) {ε : ℝ} {x : Space n} (hx : x ∈ K)
    (reflected : 2 • P x - x ∈ K) (small : ‖O (x-P x)‖ ≤ ε) :
    ‖T (x-P x)‖ ≤ risk K O T ε := by
  apply ambiguity_le_vector_risk hc O T _ small
  refine ⟨x,hx,_,reflected,?_⟩
  module

/-- The projected Gaussian program only needs the image of the enlarged prior
to lie in the full state's difference body. The omitted target costs one extra risk. -/
theorem projected_recovery {K : Set (Space n)} (hc : IsCompact K) (hn : K.Nonempty)
    (P : Endom n) (J : Space n →L[ℝ] Space t) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space p) {S : Set (Space t)}
    (hS : IsCompact S) (cv : Convex ℝ S) (sy : ∀ x ∈ S, -x ∈ S)
    (intS : (interior S).Nonempty) (solid : ∀ x ∈ S, ∀ y : Space t, (∀ i, |y i| ≤ |x i|) → y ∈ S)
    (sq : Convex ℝ (coordinateSquares S)) {C M ε κ : ℝ} (hg : gaussianGaugeBound S C)
    (hM : 0<M) (hε : 0<ε) (hκ : 2≤κ)
    (outer : ∀ x ∈ K, ‖x‖≤M ∧ J x∈S)
    (inner : ∀ x : Space n, ‖x‖≤M → J x∈S → P x ∈ κ • halfDiff K)
    (reflect : ∀ x ∈ K, 2 • P x-x ∈ K) (small : ∀ x ∈ K, ‖O (x-P x)‖ ≤ ε) :
    linearRisk K O T ε ≤ (κ*Real.sqrt (2+C^2)+1)*risk K O T ε := by
  let O' := O.comp P
  let T' := T.comp P
  let R := risk K O T ε
  have rp : 0≤R := by
    simpa [R] using ambiguity_le_vector_risk hc O T (halfDiff_zero hn)
      (by simpa using hε.le : ‖O 0‖≤ε)
  have kp : 0<κ := by linarith
  have lim (x : Space n) (hx : ‖x‖≤M) (hj : J x∈S) (ho : ‖O' x‖≤2*ε) : ‖T' x‖≤κ*R := by
    obtain ⟨z,hz,eq⟩ := inner x hx hj
    change ‖O (P x)‖≤_ at ho
    change ‖T (P x)‖≤_
    rw [←eq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos kp] at ho ⊢
    have h : ‖O z‖≤ε := (le_of_mul_le_mul_left (ho.trans (mul_le_mul_of_nonneg_right hκ hε.le)) kp)
    exact mul_le_mul_of_nonneg_left (ambiguity_le_vector_risk hc O T hz h) kp.le
  obtain ⟨mx,positive,_,_⟩ := theorem_10_1 J O' T' hS cv sy intS solid sq hM (by positivity : 0≤2*ε)
  obtain ⟨V,hV,eq⟩ := mx.1
  have pos : 0<2*ε := by positivity
  have cmp := gaussian_comparison J O' T' hS cv (prior_nhds cv sy intS) solid hg hM pos.le
    (mul_nonneg kp.le rp) (fun h => (pos.ne' h).elim) lim hV
  rw [if_neg pos.ne',show (1:ℝ)+1=2 by norm_num,eq] at cmp
  have b := Real.sqrt_le_sqrt cmp
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg kp.le rp)] at b
  obtain ⟨⟨⟨z,hz,eqz⟩,_⟩,dec⟩ := positive pos
  have bd := dec z hz eqz
  let L := Ellipsoid.quadraticDecoder (priorOperator J z) O' T' z.2.1
  change sInf _ ≤ _
  apply csInf_le (show BddBelow {r | ∃ L : Space m →L[ℝ] Space p, bounds K O T ε L r} from
    ⟨0,fun _ ⟨_,h⟩ => h.1⟩)
  refine ⟨L,by positivity,?_⟩
  intro x hx e he
  let w := x-P x
  have ow := small x hx
  have tw := tail_target hc O T P hx (reflect x hx) ow
  have noise : ‖O w+e‖≤2*ε := (norm_add_le ..).trans (by linarith)
  have core := (bd.2 x (outer x hx) (O w+e) noise).trans b
  change ‖L (O (P x)+(O w+e))-T (P x)‖≤_ at core
  have sum : P x+w=x := by dsimp [w]; abel
  rw [←add_assoc,←map_add,sum] at core
  calc ‖L (O x+e)-T x‖ = ‖(L (O x+e)-T (P x))-T w‖ := by congr 1; rw [←sub_add_eq_sub_sub,←map_add,sum]
       _ ≤ _ := (norm_sub_le ..).trans (add_le_add core tw)
       _ = _ := by dsimp [R]; ring

end Paper.NoiseWindow
