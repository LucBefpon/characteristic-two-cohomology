import PhaseTwo.FrobeniusActionHeightGraded

/-! # Canonical compatible Rees and associated graded actions -/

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
variable {J : Increasing K R} {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}

structure InducedActions (J : Increasing K R) (X : G.AlgebraAction R)
    (U : G.frobeniusTwist.AlgebraAction R) where
  rees : G.AlgebraAction J.rees
  reesTwist : G.frobeniusTwist.AlgebraAction J.rees
  gr : G.AlgebraAction J.Gr
  grTwist : G.frobeniusTwist.AlgebraAction J.Gr
  onRees : ReesInduced J X rees
  onReesTwist : ReesInduced J U reesTwist
  onGr : J.Induced X gr
  onGrTwist : J.Induced U grTwist
  projection : rees.Equivariant gr J.proj
  projectionTwist : reesTwist.Equivariant grTwist J.proj
  reesFactor : rees.Over reesTwist G.relativeFrobenius (AlgHom.id K J.rees)
  grFactor : gr.Over grTwist G.relativeFrobenius (AlgHom.id K J.Gr)

theorem actions_unique (p q : InducedActions J X U) : p = q := by
  have er := AlgebraAction.equal_of_coaction (p.onRees.unique q.onRees)
  have et := AlgebraAction.equal_of_coaction (p.onReesTwist.unique q.onReesTwist)
  have eg := AlgebraAction.equal_of_coaction (J.induced_unique X p.onGr q.onGr)
  have ev := AlgebraAction.equal_of_coaction (J.induced_unique U p.onGrTwist q.onGrTwist)
  cases p
  cases q
  cases er
  cases et
  cases eg
  cases ev
  rfl

variable [Algebra.FiniteType K A]

theorem actions_exist (s : G.Smooth)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (hs : Stable J X) : Nonempty (InducedActions J X U) := by
  obtain ⟨P,hP⟩ := rees_exists hs
  obtain ⟨Q,hQ⟩ := rees_exists ((stable_filtration s hx J).mpr hs)
  obtain ⟨Y,hY,hy⟩ := hP.quotient
  obtain ⟨V,hV,hv⟩ := hQ.quotient
  exact ⟨⟨P,Q,Y,V,hP,hQ,hY,hV,hy,hv,
    @rees_factor K A R _ _ _ _ _ _ G J X U hx P Q hP hQ,
    @gr_factor K A R _ _ _ _ _ _ G J X U Y V hx hY hV⟩⟩

def heightActions (red : G.Reductive)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R)) :
    InducedActions (half (height red X)) X U :=
  Classical.choice (actions_exist red.smooth hx (half_stable (show Stable (height red X) X from
    fun m z hz u => HeightField.height_stable red X m u z hz)))

end PhaseTwo.FrobeniusAction
