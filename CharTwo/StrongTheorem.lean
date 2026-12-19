import CharTwo.StrongFibers
import CharTwo.SymbolBiOrderFamily

/-!
# Singularities and highest weights of the family

The corollary over an algebraically closed field includes all scheme
fibers. The good filtration has rational quotient maps. The invariant
algebra is identified over k[t], including its weight support, using
the full upper unipotent subgroup scheme.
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

open Family
attribute [local instance] Flag.familyPolynomial

structure StrongAt : Prop where
  cup : Singularities G.H
  ext : Singularities G.FirstExt
  tate : Singularities G.T
  family : Singularities G.tateRees
  fibers : ∀ P : PrimeSpectrum (Polynomial K), Singularities (fiberAt G.tateRees P)
  good : ∃ J : d.GoodFiltration (G.familyUntwist red.smooth),
    J.Rational (G.separating_of_smooth red.smooth)
  scheme : F.familyUpper red.smooth = d.upperInvariants (G.familyUntwist red.smooth)
  upper : ∃ e : F.familyUpper red.smooth ≃ₐ[Polynomial K] AddMonoidAlgebra (Polynomial K) d.Λ,
    ∀ a x, x.val ∈ d.weight (G.familyUntwist red.smooth).rep a ↔
      ∀ i : d.Λ, i.val ≠ a → (e x).coeff i = 0

theorem strongAt : d.StrongAt red where
  cup := (d.strong_rings red).1
  ext := d.strong_ext red
  tate := (d.strong_rings red).2
  family := d.family_singularities red
  fibers := d.fiber_singularities red
  good := (d.family_weights red).1
  scheme := d.upperFixed_eq red _
  upper := by
    obtain ⟨u⟩ := (d.both red).2.tate_weights.upper
    exact ⟨(u.reesUpperEquiv red).symm,u.reesBasis_weight red⟩

end
end CharTwo.AffineGroup.Flag.Data

namespace CharTwo

/-- All rings and fibers, even without a chosen flag. -/
theorem strongRings (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive) :
    Singularities G.FirstExt ∧ Singularities G.T ∧ Singularities G.tateRees ∧
      ∀ P : PrimeSpectrum (Polynomial K), Singularities (Family.fiberAt G.tateRees P) := by
  obtain ⟨⟨F⟩,hd⟩ := root_data_existence K G h
  obtain ⟨d⟩ := hd F
  have r := d.strongAt h
  exact ⟨r.ext,r.tate,r.family,r.fibers⟩

/-- The singularity corollary with the representation statements for every flag. -/
theorem strongCorollary (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (h : G.Reductive) (F : G.Flag) (d : F.Data) :
    d.StrongAt h := d.strongAt h

end CharTwo

#print axioms CharTwo.strongRings
#print axioms CharTwo.strongCorollary
#print axioms CharTwo.AffineGroup.Flag.Data.family_weights
