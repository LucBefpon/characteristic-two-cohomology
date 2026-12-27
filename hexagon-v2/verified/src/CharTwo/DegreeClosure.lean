import CharTwo.DegreeBasic
import CharTwo.LocalSpectrum
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Squares, integral closure and equality

For any injection whose image contains every square, normality of
the target identifies it with the integral closure of the source
in its own fraction field. Equality of the rings then amounts to
birationality and normality of the source.
-/
namespace CharTwo.Degree
noncomputable section
open Jacobson
set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) (sq : Local.Squares f)

omit [IsDomain R] [IsDomain S] in
theorem normalized {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]
    [IsIntegrallyClosed S] (hs : Local.Squares f) :
    letI := ((algebraMap S L).comp f).toAlgebra
    IsIntegralClosure S R L := by
  let := f.toAlgebra
  let := ((algebraMap S L).comp f).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨IsFractionRing.injective S L,fun {x} => ⟨fun hx => ?_,?_⟩⟩
  · exact IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := S))
  · rintro ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := hs a
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [← map_pow,← hb]
    exact isIntegral_algebraMap (R := R) (x := b)

include sq in
theorem surjective_of_normal [IsIntegrallyClosed R] (he : degree f hf = 1) :
    Function.Surjective f := by
  intro a
  obtain ⟨z,hz⟩ := ((degree_one f hf).mp he).surjective (algebraMap S (FractionRing S) a)
  obtain ⟨b,hb⟩ := sq a
  have hi : IsIntegral R z := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    have hz2 : z^2 = algebraMap R (FractionRing R) b := by
      apply (fieldMap f hf).injective
      rw [map_pow,hz,fieldMap_apply,hb,map_pow]
    rw [hz2]
    exact isIntegral_algebraMap
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ⟨r,IsFractionRing.injective S (FractionRing S)
    (by rw [← fieldMap_apply f hf,hr,hz])⟩

include sq in
theorem surjective_iff [IsIntegrallyClosed S] :
    Function.Surjective f ↔ degree f hf = 1 ∧ IsIntegrallyClosed R := by
  constructor
  · intro h
    exact ⟨degree_bijective f hf h,
      IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f ⟨hf,h⟩).symm⟩
  · rintro ⟨h,n⟩
    exact surjective_of_normal f hf sq h

end
end CharTwo.Degree
