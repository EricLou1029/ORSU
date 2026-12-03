import Paper.CubeMaps
import Paper.CubeRisk

/-! The normalized experiment and all-noise risk lower bound in Proposition 11.1. -/
noncomputable section
namespace Paper.CubeRecovery
open ScalarPrice Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem positive_norm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Nontrivial G]
    (L : E →L[ℝ] G) (surj : Function.Surjective L) : 0<‖L‖ := by
  apply norm_pos_iff.mpr
  intro h
  obtain ⟨y,hy⟩ := exists_ne (0:G)
  obtain ⟨x,hx⟩ := surj y
  apply hy; simpa [h] using hx.symm

theorem recovery_from_cube_image {K : Set E} (compact : IsCompact K) {s : ℕ} (hs : 0<s)
    {ρ c : ℝ} (hρ : 0<ρ) (hρ1 : ρ≤1) (hc : 0<c) (_hc1 : c≤1)
    (Q : E →L[ℝ] Space ⌈(1+2/ρ)^s⌉₊)
    (inside : cube _ c ⊆ Q '' K) (outside : Q '' K ⊆ cube _ 1) :
    let d := ⌈(1+2/ρ)^s⌉₊
    let θ := 1-ρ^2/2
    let j := Real.sqrt (2*(s:ℝ)/(s+1:ℝ))
    ∃ O : E →L[ℝ] Space (d-s), ∃ T : E →L[ℝ] Space s,
      ‖O‖=1 ∧ Function.Surjective O ∧ ‖T‖=1 ∧ Function.Surjective T ∧
      ∀ ε : ℝ, 0≤ε → 0<VectorRisk.risk K O T ε ∧
        c*θ*sphericalConstant s/(j*(1+ε*‖Q‖)) ≤
          VectorRisk.linearRisk K O T ε/VectorRisk.risk K O T ε := by
  classical
  intro d θ j
  have ht : 0<θ := by dsimp [θ]; nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ1)]
  have hd : s<d := by
    have two : (2:ℝ) ≤ 1+2/ρ := by
      have : 1≤2/ρ := (le_div_iff₀ hρ).mpr (by linarith)
      linarith
    have cmp := (pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) two s).trans (Nat.le_ceil _)
    exact s.lt_two_pow_self.trans_le (by exact_mod_cast cmp)
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  let : Nonempty (Fin (d-s)) := ⟨⟨0,by omega⟩⟩
  have surQ : Function.Surjective Q := cube_map_surjective Q hc (fun _ hz => inside hz)
  obtain ⟨u,unit,net⟩ := sphere_rows hs hρ
  let U := analysisMap u
  have ent (v i) : U v i=⟪u i,v⟫ := rfl
  obtain ⟨P,V,surP,nP,null,inv,res⟩ := projective_coordinates U (analysisMap_injective u ht net)
  let P₀ := P.comp Q
  let V₀ := V.comp Q
  let a := ‖P₀‖
  let b := ‖V₀‖
  have sp : Function.Surjective P₀ := surP.comp surQ
  have sv : Function.Surjective V₀ := (show Function.Surjective V from fun x => ⟨U x,inv x⟩).comp surQ
  have ha : 0<a := positive_norm _ sp
  have hb : 0<b := positive_norm _ sv
  have aq : a ≤ ‖Q‖ := (P.opNorm_comp_le Q).trans (by simpa using mul_le_mul_of_nonneg_right nP (norm_nonneg Q))
  let O := a⁻¹ • P₀
  let T := b⁻¹ • V₀
  refine ⟨O,T,?_,?_,?_,?_,?_⟩
  · rw [show O=a⁻¹ • P₀ from rfl,norm_smul]; change |a⁻¹| * a=1; rw [abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  · intro y; obtain ⟨x,hx⟩ := sp (a • y); exact ⟨x,by simp [O,hx,smul_smul,ha.ne']⟩
  · rw [show T=b⁻¹ • V₀ from rfl,norm_smul]; change |b⁻¹| * b=1; rw [abs_of_pos (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne']
  · intro y; obtain ⟨x,hx⟩ := sv (b • y); exact ⟨x,by simp [T,hx,smul_smul,hb.ne']⟩
  intro ε he
  have Ule (i) := (unit i).le
  have lowR := cube_risk_pos compact hs Q U V P u Ule ent inv null (a:=a) hb hc he inside
  have posR : 0<VectorRisk.risk K O T ε := (div_pos hc hb).trans_le lowR
  have lower := cube_linear_risk_lower compact hs Q U V P u Ule ent inv null (a:=a) hb hc he inside
  obtain ⟨x,hx,_⟩ := inside (show (0:Space d) ∈ cube _ c from fun i => by simpa using hc.le)
  have upper := cube_risk_upper compact ⟨x,hx⟩ Q U V P ht ha hb he outside net res
  let t := Real.sqrt ((s:ℝ)/(2*(s+1:ℝ)))
  have t_pos : 0<t := by dsimp [t]; positivity
  have jt : j = 2*t := by
    dsimp [j,t]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  have jpos : 0<j := jt ▸ mul_pos (by norm_num) t_pos
  have bounds : VectorRisk.risk K O T ε * (b*θ) ≤ j*(1+ε*‖Q‖) := by
    calc _ ≤ (t*(2*(1+a*ε)/(b*θ)))*(b*θ) := mul_le_mul_of_nonneg_right upper (mul_pos hb ht).le
         _ = j*(1+ε*a) := by rw [jt]; field_simp
         _ ≤ _ := by gcongr
  refine ⟨posR,(le_div_iff₀ posR).mpr ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos jpos (by positivity))]
  have lr := (div_le_iff₀ hb).mp lower
  have ll : 0≤VectorRisk.linearRisk K O T ε := (div_pos (mul_pos hc (sphericalConstant_pos hs)) hb).le.trans lower
  calc _ = (c*sphericalConstant s)*(VectorRisk.risk K O T ε*θ) := by ring
       _ ≤ (VectorRisk.linearRisk K O T ε*b)*(VectorRisk.risk K O T ε*θ) :=
           mul_le_mul_of_nonneg_right lr (mul_pos posR ht).le
       _ = VectorRisk.linearRisk K O T ε*(VectorRisk.risk K O T ε*(b*θ)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left bounds ll

end Paper.CubeRecovery
