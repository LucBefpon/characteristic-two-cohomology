import SpringerAssignment
import SpringerSchemeWeights
import SpringerBaseChange

/-!
# The line-bundle statement for the reduced unipotent variety

The character of an O-line is determined by the functions on the
upstairs unipotent variety transforming by that character on every
test algebra. The formula includes existence and uniqueness of the
group isomorphism with this normalization.
-/
noncomputable section
namespace SpringerGeometricPicard
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.ManuscriptSpringer _root_.PhaseTwo.ManuscriptDetect
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.DerivedCover
open SpringerAffine SpringerAssignment SpringerSchemeWeights
open scoped Classical PhaseTwo.ManuscriptPicard.Unipotent SpringerCharacterModel
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C}
    {j : H.Hom G} {ρ : Y.Hom H} {p : ℕ} [Fact p.Prime] [CharP K p]
    [Algebra.FiniteType K A]

theorem classified [Algebra.FiniteType K C] (hj : j.ClosedImmersion)
    (hd : DerivedIsogeny p (j.comp ρ)) (hr : ρ.pull.toRingHom.Finite) :
    Preserves p (inclusion ρ hr) ∧ ∃ (_ : IsDomain (Coord p G)),
      ∃! e : SheafClasses (Coord p G) ≃* (connected ρ hr).scheme.Hom (splitTorus K 1),
        ∀ (X : LineSheaf (Coord p G)) χ, e (sheafClass X) = χ ↔
          Realized (pull p (j.comp ρ)).toRingHom (Transforms p (inclusion ρ hr) χ) X := by
  obtain ⟨dom,s,hq,hu,φ,hφ⟩ := hd.formula
  obtain ⟨e,he⟩ := SpringerCharacterModel.kernel_iso hj hd.finite hr
  exact ⟨SpringerSchemeWeights.preserves e he s,dom,
    assignment (Action.grading hq (identity p Y) hu) φ hφ (move e)
      (Transforms p (inclusion ρ hr)) (weight e he s)⟩

theorem picard [Algebra.FiniteType K C] (hj : j.ClosedImmersion)
    (he : RingHom.ker j.pull.toRingHom = Commutator.ideal G)
    (h : ConnectedReductive p G) (hρ : SchemeCover ρ) :
    Preserves p (inclusion ρ hρ.isogeny.finite) ∧ ∃ (_ : IsDomain (Coord p G)),
      ∃! e : SheafClasses (Coord p G) ≃*
          (connected ρ hρ.isogeny.finite).scheme.Hom (splitTorus K 1),
        ∀ (X : LineSheaf (Coord p G)) χ, e (sheafClass X) = χ ↔
          Realized (pull p (j.comp ρ)).toRingHom
            (Transforms p (inclusion ρ hρ.isogeny.finite) χ) X :=
  classified hj (SpringerSchemeComparison.derived hj he h hρ) hρ.isogeny.finite

theorem corollary10_3 (h : ConnectedReductive p G) :
    ∃ U : G.SubgroupEquations, U.ideal = Commutator.ideal G ∧
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C)
        (Y : AffineGroup K C) (ρ : Y.Hom U.scheme) (hρ : SchemeCover ρ),
        DerivedIsogeny p (U.incl.comp ρ) ∧
        Preserves p (inclusion ρ hρ.isogeny.finite) ∧ ∃ (_ : IsDomain (Coord p G)),
          ∃! e : SheafClasses (Coord p G) ≃*
              (connected ρ hρ.isogeny.finite).scheme.Hom (splitTorus K 1),
            ∀ (X : LineSheaf (Coord p G)) χ, e (sheafClass X) = χ ↔
              Realized (pull p (U.incl.comp ρ)).toRingHom
                (Transforms p (inclusion ρ hρ.isogeny.finite) χ) X := by
  obtain ⟨U,hU⟩ := SpringerDerivedSubgroup.equations p h.group
  have he := U.kernel.trans hU
  obtain ⟨C,_,_,_,Y,ρ,hρ⟩ := SpringerCorollary.exists_cover U.immersion he h
  exact ⟨U,hU,C,inferInstance,inferInstance,inferInstance,Y,ρ,hρ,
    SpringerSchemeComparison.derived U.immersion he h hρ,picard U.immersion he h hρ⟩

#print axioms classified
#print axioms picard
#print axioms corollary10_3
end SpringerGeometricPicard
