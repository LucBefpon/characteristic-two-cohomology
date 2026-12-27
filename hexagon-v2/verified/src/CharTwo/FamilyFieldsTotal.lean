import CharTwo.FamilyFieldsScalar
import CharTwo.FamilyFieldsSplitting
import CharTwo.StrongTheorem
import CharTwo.DerivedProperties
import CharTwo.VertexScalarDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Total ring of the extended Rees family over arbitrary characteristic-two fields

Over every field `K` of characteristic two (without assuming algebraic closure
or perfection) and every finite-type connected reductive `G : AffineGroup K A`,
the extended Rees algebra `G.tateRees` (and the isomorphic relative homology
algebra `G.relativeComplex.H`) is a finitely generated normal Gorenstein domain,
both globally and locally at every prime ideal.
-/
namespace CharTwo.FamilyFields
noncomputable section
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

section Transport
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

/-- Transport `RingConclusion` along a `K`-algebra equivalence. -/
theorem ringConclusion_of_algEquiv (e : S ≃ₐ[K] R) (h : RingConclusion K R) :
    RingConclusion K S := by
  let := h.finite
  let := h.domain
  let := h.normal
  exact ⟨Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective,
    Function.Injective.isDomain e.toRingHom e.injective,
    IsIntegrallyClosed.of_equiv e.symm.toRingEquiv,
    Vertex.gorenstein_equiv e.toRingEquiv h.gorenstein⟩

/-- Transport `NormalGorensteinDomain` along a `K`-algebra equivalence. -/
theorem normalGorensteinDomain_of_algEquiv [CharP K 2] (e : S ≃ₐ[K] R)
    (h : NormalGorensteinDomain K R) : NormalGorensteinDomain K S :=
  (ringConclusion_of_algEquiv e h.toRingConclusion).localized

end Transport

section TotalRing
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (G : AffineGroup K A)

/-- Over an algebraically closed field of characteristic two, `G.tateRees` is a
finitely generated normal Gorenstein domain. -/
theorem tateRees_ringConclusion_closed [IsAlgClosed K] (red : G.Reductive) :
    RingConclusion K G.tateRees := by
  have hs : Singularities G.tateRees := (strongRings K G red).2.2.1
  have hsp : SplittingDomain G.tateRees := SplittingDomain.of_stronglyFRegular hs.2
  exact ⟨Reductive.finite_tateRees, hs.2.domain, hsp.isIntegrallyClosed, hs.1⟩

/-- Over EVERY field `K` of characteristic two, `G.tateRees` is a finitely generated
normal Gorenstein domain (Theorem 11.1, total ring). -/
theorem tateRees_ringConclusion (red : G.Reductive) : RingConclusion K G.tateRees := by
  let L := AlgebraicClosure K
  have hL : (G.extendField L).Reductive := red.extendField L
  exact RingConclusion.descend (tateRees_ringConclusion_closed (G.extendField L) hL)
    (extendTateRees G L)

/-- Over EVERY field `K` of characteristic two, `G.tateRees` satisfies the full
`NormalGorensteinDomain` predicate (finite type, domain, normal, global finite
self-injective dimension, local Gorensteinness at every prime, and Ext vanishing). -/
theorem tateRees_normalGorensteinDomain (red : G.Reductive) :
    NormalGorensteinDomain K G.tateRees :=
  (tateRees_ringConclusion G red).localized

theorem tateRees_finiteType (red : G.Reductive) : Algebra.FiniteType K G.tateRees :=
  (tateRees_normalGorensteinDomain G red).finite

theorem tateRees_isDomain (red : G.Reductive) : IsDomain G.tateRees :=
  (tateRees_normalGorensteinDomain G red).domain

theorem tateRees_isIntegrallyClosed (red : G.Reductive) : IsIntegrallyClosed G.tateRees :=
  (tateRees_normalGorensteinDomain G red).normal

theorem tateRees_gorenstein (red : G.Reductive) : Gorenstein G.tateRees :=
  (tateRees_normalGorensteinDomain G red).gorenstein

theorem tateRees_gorenstein_atPrime (red : G.Reductive) (P : Ideal G.tateRees) [P.IsPrime] :
    Gorenstein (Localization.AtPrime P) :=
  (tateRees_normalGorensteinDomain G red).at_prime P

/-- The isomorphic relative homology algebra `G.relativeComplex.H` is likewise a
finitely generated normal Gorenstein domain over every characteristic-two field `K`. -/
theorem relativeHomology_normalGorensteinDomain (red : G.Reductive) :
    letI : CommRing G.relativeComplex.H := Reductive.relativeRing G.relativeComplex
    NormalGorensteinDomain K G.relativeComplex.H := by
  let : CommRing G.relativeComplex.H := Reductive.relativeRing G.relativeComplex
  exact normalGorensteinDomain_of_algEquiv (red.relativeComparison.restrictScalars K)
    (tateRees_normalGorensteinDomain G red)

end TotalRing

end
end CharTwo.FamilyFields
