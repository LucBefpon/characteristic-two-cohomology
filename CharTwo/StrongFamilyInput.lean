import CharTwo.StrongRings
import CharTwo.StrongPolynomialPairing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The graded algebra controlling singularities of the family

For the grading 2h−d on sections and degree one on the new parameter,
the polynomial algebra has a perfect residue pairing and exhaustive
Frobenius splittings. They lift to any positive filtration with this
associated graded algebra, even after an inverse scalar twist.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Vertex
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)

open FRegular
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)


abbrev familyPart := Adjoin.piece d.slopedPart

def familyGrading : Regular.Grading (algebraMap K (Polynomial d.Cartan)) d.familyPart :=
  Adjoin.grading d.slopedGrading

include red in
theorem polynomial_inputs :
    Algebra.FiniteType K (Polynomial d.Cartan) ∧ IsDomain (Polynomial d.Cartan) ∧
    Free.Connected K d.familyPart ∧ Free.ResiduePairing K d.familyPart ∧
    Strong (Polynomial d.Cartan) := by
  obtain ⟨hf,hd,he,h0,hp⟩ := d.cartan_inputs red
  let := CharP.of_ringHom_of_ne_zero (algebraMap K d.Cartan) 2 (by decide)
  obtain ⟨f,hf'⟩ := d.cartan_exhaustive red
  exact ⟨inferInstance,inferInstance,Adjoin.connected d.slopedGrading (he.sloped_connected h0),
    Adjoin.pairing d.cartanDegreeGrading d.slopedGrading (he.degree_connected h0)
      (he.sloped_connected h0) degree_positive_sloped hp,hf'.polynomial⟩

variable {R : Type} [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
  {J : Increasing K (Untwist K R)}

include red in
theorem singularities_of_family (E : Transfer.Height K J d.familyPart) : Singularities R := by
  obtain ⟨hf,hd,hc,hp,hs⟩ := d.polynomial_inputs red
  let := Transfer.Associated.domain E.equiv E.bottom
  let e := Untwist.of K R
  let := Function.Injective.isDomain e e.injective
  exact ⟨gorenstein_equiv e (E.gorenstein_from_residue d.familyGrading hc hp),
    StronglyFRegular.of_affine K (Strong.of_equiv e (E.strong d.familyGrading hc hp hs))⟩

end
end CharTwo.AffineGroup.Flag.Data

#print axioms CharTwo.AffineGroup.Flag.Data.polynomial_inputs
#print axioms CharTwo.AffineGroup.Flag.Data.singularities_of_family
