import PhaseTwo.OrbitFieldChainTwistRadical

/-! # The Frobenius image is the canonical form of the twist of the geometric reduction -/

namespace PhaseTwo.OrbitFieldChain
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
variable {L : Type} [Field L] [Algebra K L]
open Scalar
variable [IsAlgClosed L] [Algebra.FiniteType K A] [CharP K 2] [CharP L 2]
    {C : Type} [CommRing C] [Algebra L C] {j : B →+* C} (w : Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hw : FieldTest.Compatible w X Y)
    {p : B →ₐ[K] K} {q : C →ₐ[L] L} (hp : ∀ b, q (j b) = algebraMap K L (p b))
include hw hp
open FrobeniusAction


theorem geometric_iso (s : G.Smooth) (h : HeightOne (Y.schemeStabilizer q).ideal) :
    let J := reduction (Y.schemeStabilizer q) (geometric_of_perfect Y q)
    ∃ e : J.scheme.frobeniusTwist.Isomorphism ((twistSubgroup X p).scheme.extendField L),
      ((twistSubgroup X p).incl.scalarExtension L).comp e.hom =
        (baseIso (G := G) L s).hom.comp J.incl.frobeniusTwist := by
  obtain ⟨i,hi⟩ := twist_iso h (geometric_of_perfect Y q)
  obtain ⟨j,hj⟩ := twist_scalar w hw hp s
  refine ⟨i.thenIso j,?_⟩
  change (((twistSubgroup X p).incl.scalarExtension L).comp j.hom).comp i.hom = _
  rw [hj]
  change (baseIso (G := G) L s).hom.comp ((twistSubgroup Y q).incl.comp i.hom) = _
  rw [hi]

theorem geometric_domain (s : G.Smooth) (h : HeightOne (Y.schemeStabilizer q).ideal)
    (hprime : (Y.schemeStabilizer q).ideal.radical.IsPrime) :
    IsDomain (L ⊗[K] (twistSubgroup X p).Coord) := by
  let J := reduction (Y.schemeStabilizer q) (geometric_of_perfect Y q)
  let : IsDomain J.Coord := (Ideal.Quotient.isDomain_iff_prime J.ideal).mpr hprime
  let : Algebra.FiniteType L J.Coord := Algebra.FiniteType.of_surjective J.π J.immersion
  let f := J.scheme.relativeFrobenius
  obtain ⟨e,_⟩ := geometric_iso w hw hp s h
  exact Function.Injective.isDomain (f.pull.comp e.hom.pull)
    ((J.scheme.relativeFrobenius_injective J.scheme.smooth_of_domain).comp (iso_pull e).1)

end
end PhaseTwo.OrbitFieldChain
