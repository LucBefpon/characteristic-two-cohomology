import SpringerSchemeComparison
import SpringerCharacterModel
import PhaseTwo.SemisimpleCover

/-!
# The unipotent formula with no cover input, for every prime

The commutator is specified by the release's ideal on all test algebras.
The displayed character group uses morphisms over the original field
from the connected kernel of the cover of this very subgroup.
-/
noncomputable section
namespace SpringerCorollary
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptSpringer _root_.PhaseTwo.ManuscriptDetect
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Lines
open _root_.PhaseTwo.ManuscriptPicard.Unipotent _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.Rep
open scoped Classical TensorProduct PhaseTwo.ManuscriptPicard.Unipotent SpringerCharacterModel
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 170000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C}
    {j : H.Hom G} {ρ : Y.Hom H} {p : ℕ}
    [Algebra.FiniteType K A] [Fact p.Prime] [CharP K p]

variable (hj : j.ClosedImmersion) (he : RingHom.ker j.pull.toRingHom = Commutator.ideal G)
    (h : ConnectedReductive p G)
include hj he h

theorem exists_cover :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C)
      (Y : AffineGroup K C) (ρ : Y.Hom H), SchemeCover ρ := by
  by_cases ho : p = 2
  · subst p
    have red := SpringerSchemeComparison.legacy_two h
    obtain ⟨e,_⟩ := SpringerSchemeComparison.identify_two hj he red
    obtain ⟨C,_,_,_,Y,ρ,hρ⟩ := derived_exists_cover red
    exact ⟨C,inferInstance,inferInstance,inferInstance,Y,e.inv.comp ρ,
      SpringerSchemeComparison.target hρ (reverse e)⟩
  obtain ⟨C,_,_,_,Y,ρ,hρ,_⟩ := SpringerDerivedReductive.exists_cover hj he h ho
  exact ⟨C,inferInstance,inferInstance,inferInstance,Y,ρ,hρ⟩

theorem picard [Algebra.FiniteType K C] (hρ : SchemeCover ρ) :
    ∃ (_ : IsDomain (Coord p G)), Nonempty (Pic (Coord p G) ≃*
      (connected ρ hρ.isogeny.finite).scheme.Hom (splitTorus K 1)) := by
  have hd := SpringerSchemeComparison.derived hj he h hρ
  obtain ⟨e,_⟩ := SpringerCharacterModel.kernel_iso hj hd.finite hρ.isogeny.finite
  obtain ⟨hd₀,⟨u⟩⟩ := corollary10_3_unipotent hd
  exact ⟨hd₀,⟨(u.trans (SpringerCharacterModel.transport e)).trans
    (SpringerCharacterModel.characters _)⟩⟩

omit hj he in
theorem corollary10_3 :
    ∃ U : G.SubgroupEquations, U.ideal = Commutator.ideal G ∧
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C)
        (Y : AffineGroup K C) (ρ : Y.Hom U.scheme) (hρ : SchemeCover ρ)
        (_ : DerivedIsogeny p (U.incl.comp ρ)) (_ : IsDomain (Coord p G)),
        Nonempty (Pic (Coord p G) ≃*
          (connected ρ hρ.isogeny.finite).scheme.Hom (splitTorus K 1)) := by
  obtain ⟨U,hU⟩ := SpringerDerivedSubgroup.equations p h.group
  have he := U.kernel.trans hU
  obtain ⟨C,_,_,_,Y,ρ,hρ⟩ := exists_cover U.immersion he h
  exact ⟨U,hU,C,inferInstance,inferInstance,inferInstance,Y,ρ,hρ,
    SpringerSchemeComparison.derived U.immersion he h hρ,picard U.immersion he h hρ⟩

#print axioms exists_cover
#print axioms picard
#print axioms corollary10_3
end SpringerCorollary
