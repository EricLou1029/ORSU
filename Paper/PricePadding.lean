import Paper.RankPrices
import Paper.FrameSplit

/-! Exact preservation of deterministic recovery errors by Euclidean zero padding. -/
noncomputable section
namespace Paper
open Set ScalarPrice PaperGeometry
variable {n m s p : ℕ}

theorem euclidean_padding (h : s≤p) :
    ∃ I : Space s →L[ℝ] Space p, ∃ R : Space p →L[ℝ] Space s,
      (∀ x, R (I x)=x) ∧ (∀ x, ‖I x‖=‖x‖) ∧ (∀ y, ‖R y‖≤‖y‖) := by
  let t := p-s
  let e := finSumFinEquiv.trans (finCongr (show s+t=p by dsimp [t]; omega))
  let u := frameSplit (EuclideanSpace.basisFun (Fin p) ℝ).orthonormal e
  let J := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space s) (Space t)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Space s) (Space t))
  let I := u.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp J
  let R := (WithLp.fstL 2 ℝ (Space s) (Space t)).comp u.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨I,R,fun x => ?_,fun x => ?_,fun y => ?_⟩
  · change (u (u.symm (J x))).fst=x
    rw [u.apply_symm_apply]; rfl
  · change ‖u.symm (J x)‖=‖x‖
    rw [u.symm.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖x‖^2+‖(0:Space t)‖^2=‖x‖^2; simp
  · exact (WithLp.norm_fst_le (Space s) (u y)).trans_eq (u.norm_map y)

theorem pad_target_errors_norm (K : Set (Space n)) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space s) (h : s≤p) :
    ∃ T' : Space n →L[ℝ] Space p, ‖T'‖≤‖T‖ ∧ ∀ ε,
      VectorRisk.risk K O T' ε=VectorRisk.risk K O T ε ∧
      VectorRisk.linearRisk K O T' ε=VectorRisk.linearRisk K O T ε := by
  obtain ⟨I,R,inv,isom,contract⟩ := euclidean_padding h
  refine ⟨I.comp T,(I.comp T).opNorm_le_bound (norm_nonneg _) (fun x => (isom (T x)).le.trans (T.le_opNorm x)),fun ε => ?_⟩
  have up {b : ℝ} {f : Space m → Space s} (hb : VectorRisk.bounds K O T ε f b) :
      VectorRisk.bounds K O (I.comp T) ε (I ∘ f) b := by
    refine ⟨hb.1,fun x hx e he => ?_⟩
    change ‖I (f (O x+e))-I (T x)‖≤b
    rw [←map_sub,isom]; exact hb.2 x hx e he
  have down {b : ℝ} {f : Space m → Space p} (hb : VectorRisk.bounds K O (I.comp T) ε f b) :
      VectorRisk.bounds K O T ε (R ∘ f) b := by
    refine ⟨hb.1,fun x hx e he => ?_⟩
    change ‖R (f (O x+e))-T x‖≤b
    rw [←inv (T x),←map_sub]
    exact (contract _).trans (hb.2 x hx e he)
  constructor
  · apply congrArg sInf; ext b
    exact ⟨fun ⟨f,hf,hb⟩ => ⟨R ∘ f,R.continuous.measurable.comp hf,down hb⟩,
      fun ⟨f,hf,hb⟩ => ⟨I ∘ f,I.continuous.measurable.comp hf,up hb⟩⟩
  · apply congrArg sInf; ext b
    exact ⟨fun ⟨L,hb⟩ => ⟨R.comp L,down hb⟩,fun ⟨L,hb⟩ => ⟨I.comp L,up hb⟩⟩

theorem pad_target_errors (K : Set (Space n)) (O : Space n →L[ℝ] Space m)
    (T : Space n →L[ℝ] Space s) (h : s≤p) :
    ∃ T' : Space n →L[ℝ] Space p, ∀ ε,
      VectorRisk.risk K O T' ε=VectorRisk.risk K O T ε ∧
      VectorRisk.linearRisk K O T' ε=VectorRisk.linearRisk K O T ε := by
  obtain ⟨T',_,errors⟩ := pad_target_errors_norm K O T h
  exact ⟨T',errors⟩

theorem pad_observation_errors_norm (K : Set (Space n)) (O : Space n →L[ℝ] Space s)
    (T : Space n →L[ℝ] Space m) (h : s≤p) :
    ∃ O' : Space n →L[ℝ] Space p, ‖O'‖≤‖O‖ ∧ ∀ ε,
      VectorRisk.risk K O' T ε=VectorRisk.risk K O T ε ∧
      VectorRisk.linearRisk K O' T ε=VectorRisk.linearRisk K O T ε := by
  obtain ⟨I,R,inv,isom,contract⟩ := euclidean_padding h
  refine ⟨I.comp O,(I.comp O).opNorm_le_bound (norm_nonneg _) (fun x => (isom (O x)).le.trans (O.le_opNorm x)),fun ε => ?_⟩
  have up {b : ℝ} {f : Space s → Space m} (hb : VectorRisk.bounds K O T ε f b) :
      VectorRisk.bounds K (I.comp O) T ε (f ∘ R) b := by
    refine ⟨hb.1,fun x hx e he => ?_⟩
    change ‖f (R (I (O x)+e))-T x‖≤b
    rw [map_add,inv]; exact hb.2 x hx (R e) ((contract e).trans he)
  have down {b : ℝ} {f : Space p → Space m} (hb : VectorRisk.bounds K (I.comp O) T ε f b) :
      VectorRisk.bounds K O T ε (f ∘ I) b := by
    refine ⟨hb.1,fun x hx e he => ?_⟩
    change ‖f (I (O x+e))-T x‖≤b
    rw [map_add]; exact hb.2 x hx (I e) ((isom e).trans_le he)
  constructor
  · apply congrArg sInf; ext b
    exact ⟨fun ⟨f,hf,hb⟩ => ⟨f ∘ I,hf.comp I.continuous.measurable,down hb⟩,
      fun ⟨f,hf,hb⟩ => ⟨f ∘ R,hf.comp R.continuous.measurable,up hb⟩⟩
  · apply congrArg sInf; ext b
    exact ⟨fun ⟨L,hb⟩ => ⟨L.comp I,down hb⟩,fun ⟨L,hb⟩ => ⟨L.comp R,up hb⟩⟩

theorem pad_observation_errors (K : Set (Space n)) (O : Space n →L[ℝ] Space s)
    (T : Space n →L[ℝ] Space m) (h : s≤p) :
    ∃ O' : Space n →L[ℝ] Space p, ∀ ε,
      VectorRisk.risk K O' T ε=VectorRisk.risk K O T ε ∧
      VectorRisk.linearRisk K O' T ε=VectorRisk.linearRisk K O T ε := by
  obtain ⟨O',_,errors⟩ := pad_observation_errors_norm K O T h
  exact ⟨O',errors⟩

theorem normalizedPrice_mono_dims (K : Set (Space n)) {m' p' : ℕ} (hm : m≤m') (hp : p≤p') (ε : ℝ) :
    normalizedPrice m p K ε ≤ normalizedPrice m' p' K ε := by
  apply iSup_le; intro O; apply iSup_le; intro T
  obtain ⟨T',tn,ht⟩ := pad_target_errors_norm K O.val T.val hp
  obtain ⟨O',on,ho⟩ := pad_observation_errors_norm K O.val T' hm
  obtain ⟨h₁,h₂⟩ := ht ε
  obtain ⟨h₃,h₄⟩ := ho ε
  rw [←h₁,←h₂,←h₃,←h₄]
  apply le_iSup_of_le (⟨O',on.trans O.property⟩ : {L : Space n →L[ℝ] Space m' // ‖L‖≤1})
  apply le_iSup_of_le (⟨T',tn.trans T.property⟩ : {L : Space n →L[ℝ] Space p' // ‖L‖≤1})
  exact le_rfl

theorem noiselessPrice_mono_dims (K : Set (Space n)) {m' p' : ℕ} (hm : m≤m') (hp : p≤p') :
    noiselessPrice m p K≤noiselessPrice m' p' K := by
  apply iSup_le; intro O; apply iSup_le; intro T
  obtain ⟨T',ht⟩ := pad_target_errors K O T hp
  obtain ⟨O',ho⟩ := pad_observation_errors K O T' hm
  obtain ⟨h₁,h₂⟩ := ht 0
  obtain ⟨h₃,h₄⟩ := ho 0
  rw [←h₁,←h₂,←h₃,←h₄]
  exact le_iSup_of_le O' (le_iSup_of_le T' le_rfl)

end Paper
