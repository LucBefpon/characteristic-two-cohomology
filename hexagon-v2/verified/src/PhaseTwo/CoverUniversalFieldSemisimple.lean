import PhaseTwo.CoverUniversalField
import PhaseTwo.DerivedCoverSemisimple

/-!
# Universal property for a semisimple target and the derived group
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Algebra.FiniteType K C]

section Semisimple
variable [IsAlgClosed L] [CharP L 2]

omit [Algebra.FiniteType K C] in
theorem perfect_source (hπ : SchemeCover (π.scalarExtension L)) (hH : Semisimple H) :
    _root_.commutator ((Y.extendField L).Point L) = ⊤ :=
  isogeny_perfect hπ.reductive hπ.isogeny (hH.extendField L).perfect

theorem universal_semisimple (hπ : SchemeCover (π.scalarExtension L)) (hH : Semisimple H)
    (hz : Z.Reductive) (hρ : CentralIsogeny ρ) :
    ∃! f : Y.Hom Z, ρ.comp f = π :=
  universal hπ (perfect_source hπ hH) hz hρ

theorem compare_semisimple (hπ : SchemeCover (π.scalarExtension L)) (hH : Semisimple H)
    (hρ : SchemeCover (ρ.scalarExtension L)) :
    ∃! e : Y.Isomorphism Z, ρ.comp e.hom = π :=
  compare hπ (perfect_source hπ hH) hρ (perfect_source hρ hH)

end Semisimple

section Derived
variable [CharP K 2] (red : H.Reductive) {p : Y.Hom (Commutator.group red)}
    {r : Z.Hom (Commutator.group red)}

theorem universal_derived (h : SchemeCover p)
    (hs : SimplyConnected (Y.extendField (AlgebraicClosure K)))
    (hz : Z.Reductive) (hr : CentralIsogeny r) :
    ∃! f : Y.Hom Z, r.comp f = p := by
  let := Commutator.finite red
  let L := AlgebraicClosure K
  have hp : SchemeCover (p.scalarExtension L) :=
    ⟨h.reductive.extendField L,Clauses.centralIsogeny_scalarExtension L h.isogeny,hs⟩
  exact universal_semisimple hp (commutator_semisimple red) hz hr

theorem compare_derived (h : SchemeCover p)
    (hs : SimplyConnected (Y.extendField (AlgebraicClosure K)))
    (h' : SchemeCover r) (hs' : SimplyConnected (Z.extendField (AlgebraicClosure K))) :
    ∃! e : Y.Isomorphism Z, r.comp e.hom = p := by
  let := Commutator.finite red
  let L := AlgebraicClosure K
  have hp : SchemeCover (p.scalarExtension L) :=
    ⟨h.reductive.extendField L,Clauses.centralIsogeny_scalarExtension L h.isogeny,hs⟩
  have hr : SchemeCover (r.scalarExtension L) :=
    ⟨h'.reductive.extendField L,Clauses.centralIsogeny_scalarExtension L h'.isogeny,hs'⟩
  exact compare_semisimple hp (commutator_semisimple red) hr

end Derived

end PhaseTwo.CoverField
