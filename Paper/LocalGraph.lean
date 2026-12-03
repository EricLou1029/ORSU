import Paper.LocalGraphEstimates
import Paper.FrameSplit

/-! Graph representation of a spectrally separated leading space (Appendix J). -/
noncomputable section
namespace Paper.LocalGraph
open Set PaperGeometry ScalarPrice
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private def head (v : E) : HilbertPair E F := WithLp.toLp 2 (v,0)
private def tail (w : F) : HilbertPair E F := WithLp.toLp 2 (0,w)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem qdiff (A C : HilbertPair E F →L[ℝ] HilbertPair E F) (z : HilbertPair E F) :
    ⟪C z,z⟫-⟪A z,z⟫ ≤ ‖C-A‖*‖z‖^2 := by
  rw [←inner_sub_left]
  calc ⟪(C-A) z,z⟫ ≤ ‖(C-A) z‖*‖z‖ := real_inner_le_norm _ _
       _ ≤ (‖C-A‖*‖z‖)*‖z‖ := mul_le_mul_of_nonneg_right ((C-A).le_opNorm _) (norm_nonneg _)
       _ = _ := by ring

/-- A rotation aligning the perturbed eigenspaces yields the sharp graph estimates.
The parameters a and b are the nominal head floor and tail ceiling. -/
theorem graph_of_split (H : E →L[ℝ] E) (L : F →L[ℝ] F)
    (C : HilbertPair E F →L[ℝ] HilbertPair E F)
    (R : HilbertPair E F ≃ₗᵢ[ℝ] HilbertPair E F)
    {a b δ : ℝ} (hδ : 0<δ) (hg : 2*δ<a-b)
    (hC : C.IsSymmetric) (hd : ‖C-blockDiagonal H L‖≤δ)
    (hh : ∀ v, a*‖v‖^2≤⟪H v,v⟫) (hl : ∀ w, ⟪L w,w⟫≤b*‖w‖^2)
    (hH : ∀ v : E, (a-δ)*‖v‖^2≤⟪C (R (WithLp.toLp 2 (v,(0:F)))),R (WithLp.toLp 2 (v,0))⟫)
    (hL : ∀ w : F, ⟪C (R (WithLp.toLp 2 ((0:E),w))),R (WithLp.toLp 2 (0,w))⟫≤(b+δ)*‖w‖^2)
    (hinv : ∀ v : E, ∃ t : E, C (R (WithLp.toLp 2 (v,(0:F))))=R (WithLp.toLp 2 (t,0))) :
    ∃ X : E →L[ℝ] F,
      range (fun v : E => R (WithLp.toLp 2 (v,(0:F))))=range (graphVector X) ∧
      ‖X‖^2≤factor δ (a-b)-1 ∧ ‖residual H L X‖≤factor δ (a-b)*δ := by
  let A := blockDiagonal H L
  have hdn : ‖A-C‖≤δ := (norm_sub_rev A C).le.trans hd
  have ht (w : F) : ⟪C (tail w),tail w⟫≤(b+δ)*‖w‖^2 := by
    have h := qdiff A C (tail w)
    have he : ⟪A (tail w),tail w⟫=⟪L w,w⟫ := by change ⟪H 0,0⟫+⟪L w,w⟫=_; simp
    have hn : ‖tail (E:=E) w‖^2=‖w‖^2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [tail]
    rw [he,hn] at h
    nlinarith only [hl w,h,mul_le_mul_of_nonneg_right hd (sq_nonneg ‖w‖)]
  have hb (v : E) : (a-δ)*‖v‖^2≤⟪C (head v),head v⟫ := by
    have h := qdiff C A (head v)
    have he : ⟪A (head v),head v⟫=⟪H v,v⟫ := by change ⟪H v,v⟫+⟪L 0,0⟫=_; simp
    have hn : ‖head (F:=F) v‖^2=‖v‖^2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [head]
    rw [he,hn] at h
    nlinarith only [hh v,h,mul_le_mul_of_nonneg_right hdn (sq_nonneg ‖v‖)]
  let f : E →ₗ[ℝ] HilbertPair E F := {
    toFun := fun v => R (head v)
    map_add' := fun x y => by rw [←R.map_add]; apply congrArg R; apply WithLp.ofLp_injective 2; exact Prod.ext rfl (zero_add (0:F)).symm
    map_smul' := fun t x => by change _=t • _; rw [←R.map_smul]; apply congrArg R; apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_zero t : t • (0:F)=0).symm }
  let p := (WithLp.fstL 2 ℝ E F).toLinearMap.comp f
  have pi : Function.Injective p := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have eq : f v=tail (f v).snd := by apply WithLp.ofLp_injective 2; exact Prod.ext hv rfl
    have hn : ‖v‖^2=‖(f v).snd‖^2 := by
      calc ‖v‖^2 = ‖f v‖^2 := by change _=‖R (head v)‖^2; rw [R.norm_map,WithLp.prod_norm_sq_eq_of_L2]; simp [head]
           _ = ‖(f v).snd‖^2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖p v‖^2+_=_; simp [hv]
    have lo := hH v
    change (a-δ)*‖v‖^2≤⟪C (f v),f v⟫ at lo
    rw [eq] at lo
    have up := ht (f v).snd
    rw [←hn] at up
    by_contra h
    have hp := mul_pos (show 0<(a-δ)-(b+δ) by linarith) (sq_pos_of_pos (norm_pos_iff.mpr h))
    linarith
  let e := LinearEquiv.ofInjectiveEndo p pi
  let X := ((WithLp.sndL 2 ℝ E F).toLinearMap.comp (f.comp e.symm.toLinearMap)).toContinuousLinearMap
  have graph (v : E) : f v=graphVector X (e v) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · rfl
    change (f v).snd=(f (e.symm (e v))).snd
    rw [e.symm_apply_apply]
  have back (v : E) : graphVector X v=f (e.symm v) := by rw [graph,e.apply_symm_apply]
  have range_eq : range f=range (graphVector X) := by
    ext z; constructor
    · rintro ⟨v,rfl⟩; exact ⟨_,(graph v).symm⟩
    · rintro ⟨v,rfl⟩; exact ⟨_,(back v).symm⟩
  have inv (v : E) : (C (graphVector X v)).snd=X (C (graphVector X v)).fst := by
    obtain ⟨t,ht'⟩ := hinv (e.symm v)
    rw [back]; change C (f (e.symm v))=f t at ht'
    rw [ht',graph]; rfl
  have small : ‖X‖<1 := by
    refine graph_norm_lt_one X C hC inv (fun v w hv hw => ?_) (show b+δ<a-δ by linarith) ?_ ?_
    · have h1 := ht w; have h2 := hb v; rw [hv] at h2; rw [hw] at h1
      exact h1.trans_lt ((by nlinarith : (b+δ)*1^2<(a-δ)*1^2).trans_le h2)
    · intro v; rw [back]
      have hn : ‖f (e.symm v)‖^2=‖e.symm v‖^2 := by
        change ‖R (head _)‖^2=_; rw [R.norm_map,WithLp.prod_norm_sq_eq_of_L2]; simp [head]
      rw [hn]; exact hH _
    · intro z hz
      let y := R.symm z
      have test := hz (e y.fst)
      rw [←graph] at test
      change ⟪z,R (head y.fst)⟫=0 at test
      rw [←R.symm.inner_map_map,R.symm_apply_apply] at test
      change ⟪y.fst,y.fst⟫+⟪y.snd,0⟫=0 at test
      have h0 : y.fst=0 := by simpa using test
      have hy : y=tail y.snd := by apply WithLp.ofLp_injective 2; exact Prod.ext h0 rfl
      have zeq : z=R (tail y.snd) := by rw [←hy]; exact (R.apply_symm_apply z).symm
      have hn : ‖z‖^2=‖y.snd‖^2 := by
        calc ‖z‖^2=‖y‖^2 := by simp [y]
             _=‖y.snd‖^2 := by rw [WithLp.prod_norm_sq_eq_of_L2,h0]; simp
      rw [hn,zeq]; exact hL _
  have res := (invariant_residual_bound H L X C inv).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have slope := slope_squared hδ hg (norm_nonneg X) small ((sylvester_gap H L X hh hl).trans res)
  exact ⟨X,range_eq,slope,res.trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le)⟩

end Paper.LocalGraph
