import PhaseTwo.DScheme
import CharTwo.TowerCompatibility

/-!
# Independence of the overfield in Theorem D

A contraction after arbitrary field extension already implies the
absolute criterion. Extend it again to an algebraic closure of the
larger field, and transport along the tower isomorphism. The canonical
integration on this overfield descends all the way to the ground field.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

variable (L : Type) [Field L] [Algebra K L]

theorem absolute_closed_iff [CharP L 2] [IsAlgClosed L] (red : G.Reductive) :
    TypeACEtaleCover (red.extendField L) ↔ DerivedCover.Absolute red := by
  have h := theoremD_scheme_field red
  constructor
  · intro hac
    obtain ⟨ψ,_,_⟩ := Ground.unique_over_field red hac
    exact (h.out 2 1).mp (show AbstractVarietyIso K G from ⟨ψ⟩)
  intro ha
  exact Criteria.of_contraction _ (Ground.geometric_contraction (L := L) red ((h.out 1 4).mp ha))

theorem contraction_extension_iff (red : G.Reductive) :
    A1Contractible L (G.extendField L).Involutions ↔ A1Contractible K G.Involutions := by
  refine ⟨?_,Ground.geometric_contraction red⟩
  intro h
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have hh := Ground.geometric_contraction (L := M) (red.extendField L) h
  have ht := a1Contractible_of_equiv (G.towerIso L M).onInvolutions.symm hh
  have ha := (absolute_closed_iff M red).mp (Criteria.of_contraction (red.extendField M) ht)
  exact ((theoremD_scheme_field red).out 1 4).mp ha

variable [CharP L 2]

theorem theoremD_extension (red : G.Reductive) :
    List.TFAE [DerivedCover.Absolute red, DerivedCover.Absolute (red.extendField L),
      AbstractVarietyIso K G, AbstractVarietyIso L (G.extendField L),
      StableAbstractVarietyIso K G, StableAbstractVarietyIso L (G.extendField L),
      A1Contractible K G.Involutions, A1Contractible L (G.extendField L).Involutions] := by
  have h := theoremD_scheme_field red
  have q := theoremD_scheme_field (red.extendField L)
  tfae_have 1 ↔ 7 := h.out 1 4
  tfae_have 2 ↔ 8 := q.out 1 4
  tfae_have 3 ↔ 7 := h.out 2 4
  tfae_have 4 ↔ 8 := q.out 2 4
  tfae_have 5 ↔ 7 := h.out 3 4
  tfae_have 6 ↔ 8 := q.out 3 4
  tfae_have 8 ↔ 7 := contraction_extension_iff L red
  tfae_finish

end
end PhaseTwo
