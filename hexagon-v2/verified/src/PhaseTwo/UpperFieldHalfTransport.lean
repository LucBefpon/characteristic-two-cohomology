import PhaseTwo.UpperFieldLower
import PhaseTwo.UpperFieldRecognitionTwist

/-! # Opposite Borels and the torus chart after geometric base change -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ} {σ : K ≃+* K}

theorem Transport.half_eq (p : Transport σ G H) (T : G.Torus r) (η : Lattice r) :
    p.homeo.sub (T.half η) = (p.torus T).half η := by
  have e : p.homeo.sub (T.rising η) = (p.torus T).rising η := by
    apply Subgroup.ext
    intro x
    obtain ⟨x,rfl⟩ := p.points.surjective x
    rw [p.mem_sub,p.rising]
  rw [Torus.half,Torus.half,map_sup,e,p.torus_range]

open HeightField
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
    {F : (G.extendField L).Flag} {τ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F τ) (red : G.Reductive) (d : F.Data)

theorem plus_eq :
    ((frobTransport red L).flag F).plus =
      ((frobTransport red L).flag F).T.half d.twiceRho := by
  change (frobTransport red L).homeo.sub F.plus = _
  rw [(d.halves (red.extendField L)).1,Transport.half_eq]

theorem minus_eq :
    ((frobTransport red L).flag F).minus =
      ((frobTransport red L).flag F).T.half (-d.twiceRho) := by
  change (frobTransport red L).homeo.sub F.minus = _
  rw [(d.halves (red.extendField L)).2,Transport.half_eq]

include hs in
theorem Matches.torus_base (S : Type) [CommRing S] [Algebra L S] :
    ((τ.scalarExtension L).point (R := S)).range =
      ((Hull.incl ((frobTransport red L).flag F).T.τ.range).point (R := S)).range := by
  let := splitTorus_finiteType K F.rank
  have sep := ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  have e : ((τ.scalarExtension L).point (R := L)).range = ((frobTransport red L).flag F).T.τ.range := by
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨t,rfl⟩ := squared_surjective K p
      exact ⟨_,(hs.chart red t).symm⟩
    rintro ⟨t,rfl⟩
    obtain ⟨z,rfl⟩ := tuple_squared t
    exact ⟨_,hs.chart red z⟩
  rw [(ABReview.closed_scalar L (hs.maximal red).1).image_hull sep,e]

end PhaseTwo.UpperField
