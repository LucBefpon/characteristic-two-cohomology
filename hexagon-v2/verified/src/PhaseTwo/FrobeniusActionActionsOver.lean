import PhaseTwo.FrobeniusActionActionsPoints

/-! # Filtered pullbacks and the induced actions -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
open HeightField HeightGraded
variable {J : Increasing K R} {P : Increasing K S}
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S}
    {π : G.Hom H} {f : S →ₐ[K] R} (hf : P.Preserves J f)
    (he : X.Over Y π f)

include he
omit [CharP K 2] in
theorem rees_over {Z : G.AlgebraAction J.rees} {W : H.AlgebraAction P.rees}
    (hz : ReesInduced J X Z) (hw : ReesInduced P Y W) : Z.Over W π hf.reesMap := by
  apply AlgebraAction.over_action.mpr
  intro u y
  apply rees_ext
  intro m
  rw [hz,hf.coeff,hf.coeff,hw,AlgebraAction.over_action.mp he]

omit [CharP K 2] in
theorem gr_over {Z : G.AlgebraAction J.Gr} {W : H.AlgebraAction P.Gr}
    (hz : J.Induced X Z) (hw : P.Induced Y W) : Z.Over W π hf.grMap := by
  apply AlgebraAction.over_action.mpr
  intro u y
  induction y using P.induction with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | hom m x =>
    rw [hf.grMap_term]
    obtain ⟨_,h⟩ := hz m ⟨_,hf m x.val x.property⟩ u
    obtain ⟨_,k⟩ := hw m x (π.dual u)
    rw [h,k,hf.grMap_term]
    exact congrArg (J.term m) (Subtype.ext (AlgebraAction.over_action.mp he u x.val))

variable {U : G.frobeniusTwist.AlgebraAction R} {V : H.frobeniusTwist.AlgebraAction S}
    [Algebra.FiniteType K A] (s : G.Smooth)

include s in
theorem actions_over (p : InducedActions J X U) (q : InducedActions P Y V) :
    p.rees.Over q.rees π hf.reesMap ∧ p.gr.Over q.gr π hf.grMap ∧
      p.reesTwist.Over q.reesTwist π.frobeniusTwist hf.reesMap ∧
      p.grTwist.Over q.grTwist π.frobeniusTwist hf.grMap := by
  have hr : p.rees.Over q.rees π hf.reesMap := rees_over hf he p.onRees q.onRees
  have hg : p.gr.Over q.gr π hf.grMap := gr_over hf he p.onGr q.onGr
  exact ⟨hr,hg,hr.frobeniusTwist s p.reesFactor q.reesFactor,
    hg.frobeniusTwist s p.grFactor q.grFactor⟩

end PhaseTwo.FrobeniusAction
