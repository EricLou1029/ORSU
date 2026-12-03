import Paper.FixedLimits

/-! Exactly tail-supported observations at zero noise in the fixed-experiment limit. -/
noncomputable section
namespace Paper.FixedExperiment
open Set Metric ScalarPrice PaperGeometry VectorRisk
open scoped RealInnerProductSpace Topology
variable {E F N G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
variable (c : Geometry E F)
def liftTail (J : F →L[ℝ] N) : HilbertPair E F →L[ℝ] N := J.comp (WithLp.sndL 2 ℝ E F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] in
theorem head_lift (J : F →L[ℝ] N) : headMap (liftTail (E:=E) J)=0 := by
  ext x; change J 0=0; exact J.map_zero
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] in
theorem tail_lift (J : F →L[ℝ] N) : tailMap (liftTail (E:=E) J)=J := by
  ext x; rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] [FiniteDimensional ℝ G] in
theorem tail_values (O : F →L[ℝ] N) (T : F →L[ℝ] G) (w : HilbertPair F N) (zero : w.snd=0) :
    projected (liftTail (E:=E) O) w=O w.fst ∧
      centered (liftTail (E:=E) O) (liftTail T) w=T w.fst := by
  have dist : disturbance (liftTail (E:=E) O) w=O w.fst := by
    change tailMap (liftTail O) w.fst+w.snd=O w.fst
    rw [tail_lift,zero,add_zero]
  have proj0 : projector (liftTail (E:=E) O)=0 := by simp [projector,head_lift]
  constructor
  · change disturbance (liftTail O) w-projector (liftTail (E:=E) O) (disturbance (liftTail O) w)=_
    rw [dist,proj0]; simp
  · change tailMap (liftTail T) w.fst-nominal (liftTail (E:=E) O) (liftTail T) (disturbance (liftTail O) w)=_
    simp [tail_lift,nominal,head_lift]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] [FiniteDimensional ℝ G] in
theorem tail_relation (O : F →L[ℝ] N) (T : F →L[ℝ] G) :
    limitingRelation c (liftTail O) (liftTail T) 0 =
      (fun z : F => (((0:N),O z),T z)) '' tailSet c := by
  ext q; constructor
  · rintro ⟨p,bud,rfl⟩
    have zmem : (evaluate p).fst∈tailSet c := ⟨p.1,by simpa using bud.1,p.2.1,bud.2.1,rfl⟩
    have no : (evaluate p).snd=0 := by change p.2.2=0; simpa using bud.2.2
    obtain ⟨op,tar⟩ := tail_values (E:=E) O T (evaluate p) no
    exact ⟨_,zmem,by simp [coordinates,op,tar,head_lift]⟩
  · rintro ⟨z,⟨u,hu,X,hX,rfl⟩,rfl⟩
    let p : Witness E F N := (u,X,0)
    have no : (evaluate p).snd=0 := rfl
    obtain ⟨op,tar⟩ := tail_values (E:=E) O T (evaluate p) no
    refine ⟨p,⟨by simpa [p] using hu,hX,by simp [p]⟩,?_⟩
    simp [coordinates,head_lift,op,tar]; exact ⟨rfl,rfl⟩

theorem tail_unrestricted [MeasurableSpace N] [BorelSpace N] [MeasurableSpace G]
    (O : F →L[ℝ] N) (T : F →L[ℝ] G) :
    unrestrictedCoefficient c (liftTail O) (liftTail T) 0=VectorRisk.risk (tailSet c) O T 0 := by
  have hn : (tailSet c).Nonempty := ⟨0,0,by simpa using c.amplitude_pos.le,zero_direction c 0⟩
  rw [risk_eq_sup_fiberRadius (tail_compact c) hn O T le_rfl,unrestrictedCoefficient,width,tail_relation]
  let R := (fun z : F => (((0:N),O z),T z)) '' tailSet c
  have fiber0 (y : N) : {z : G | (((0:N),y),z)∈R}=fiber (tailSet c) O T 0 y := by
    ext t; constructor
    · rintro ⟨z,hz,eq⟩
      have oz : O z=y := congrArg (fun u : (N×N)×G => u.1.2) eq
      exact ⟨z,⟨hz,by simp [oz]⟩,congrArg Prod.snd eq⟩
    · rintro ⟨z,⟨hz,obs⟩,rfl⟩
      have eq := sub_eq_zero.mp (norm_le_zero_iff.mp obs)
      exact ⟨z,hz,by rw [eq]⟩
  apply congrArg sSup; ext r; constructor
  · rintro ⟨⟨u,y⟩,⟨t,⟨z,hz,eq⟩⟩,rfl⟩
    have uz : 0=u := congrArg (fun p : (N×N)×G => p.1.1) eq
    subst u
    exact ⟨y,⟨t,(fiber0 y) ▸ ⟨z,hz,eq⟩⟩,congrArg fiberRadius (fiber0 y).symm⟩
  · rintro ⟨y,⟨t,ht⟩,rfl⟩
    refine ⟨(0,y),⟨t,?_⟩,congrArg fiberRadius (fiber0 y)⟩
    change t∈{z : G | (((0:N),y),z)∈R}; rwa [fiber0]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ N] [FiniteDimensional ℝ G] in
theorem tail_linear (O : F →L[ℝ] N) (T : F →L[ℝ] G) :
    linearCoefficient c (liftTail O) (liftTail T) 0=VectorRisk.linearRisk (tailSet c) O T 0 := by
  unfold linearCoefficient VectorRisk.linearRisk
  congr 1; ext r
  constructor
  · rintro ⟨D,nonneg,all⟩; refine ⟨D,nonneg,?_⟩
    intro z hz e he
    let w : HilbertPair F N := WithLp.toLp 2 (z,0)
    have hw : w∈effectiveBody c 0 := ⟨hz,by simp [w]⟩
    obtain ⟨op,tar⟩ := tail_values (E:=E) O T w rfl
    simpa only [op,tar,show w.fst=z from rfl] using all w hw e he
  · rintro ⟨D,nonneg,all⟩; refine ⟨D,nonneg,?_⟩
    intro w hw e he
    have no := norm_le_zero_iff.mp hw.2
    obtain ⟨op,tar⟩ := tail_values (E:=E) O T w no
    rw [op,tar]; exact all _ hw.1 _ he
end Paper.FixedExperiment
