import PhaseTwo.CoverAscentSplit
import CharTwo.TowerGroup

/-!
# Geometric simple connectedness over arbitrary field extensions

Embed an algebraic closure of the ground field in an algebraically
closed overfield. The commutator criterion gives ascent between the
closed fields. A scalar tower and descent give the result over any
intermediate field, without a separability or perfection hypothesis.
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} {π : G.Hom H}

theorem SimplyConnected.geometric_field (L : Type) [Field L] [Algebra K L] [IsAlgClosed L]
    (hs : Semisimple G) :
    SimplyConnected (G.extendField (AlgebraicClosure K)) ↔ SimplyConnected (G.extendField L) := by
  let E := AlgebraicClosure K
  let i : E →ₐ[K] L := IsAlgClosed.lift
  let : Algebra E L := i.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  constructor
  · intro h
    have he := CoverAscent.closed_ascent (hs.extendField E) h L
    exact he.iso (reverse (G.towerIso E L))
  intro h
  exact (h.iso (G.towerIso E L)).descend

theorem SimplyConnected.geometric_tower (L : Type) [Field L] [Algebra K L]
    (hs : Semisimple G) :
    SimplyConnected (G.extendField (AlgebraicClosure K)) ↔
      SimplyConnected ((G.extendField L).extendField (AlgebraicClosure L)) := by
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  exact (SimplyConnected.geometric_field M hs).trans
    ⟨fun h => h.iso (G.towerIso L M),fun h => h.iso (reverse (G.towerIso L M))⟩

theorem SimplyConnected.ascend (L : Type) [Field L] [Algebra K L] (hs : Semisimple G)
    (h : SimplyConnected (G.extendField (AlgebraicClosure K))) :
    SimplyConnected (G.extendField L) :=
  ((SimplyConnected.geometric_tower L hs).mp h).descend

theorem SchemeCover.ascend (L : Type) [Field L] [Algebra K L] (hs : Semisimple G)
    (hπ : SchemeCover π) (h : SimplyConnected (G.extendField (AlgebraicClosure K))) :
    SchemeCover (π.scalarExtension L) :=
  ⟨hπ.reductive.extendField L,(Rep.centralIsogeny_extension_iff L π).mpr hπ.isogeny,
    SimplyConnected.ascend L hs h⟩

end
end PhaseTwo.DerivedCover
