import SpringerLegacyRadical
import PhaseTwo.ManuscriptLineAll

/-!
# Corollary 10.3 with a geometrically categorical cover

These are the hypotheses of the release presentation with just its final
root condition replaced by the geometric central-isogeny test. Perfectness,
a choice of root data, and the basis condition are all deduced.
-/
noncomputable section
namespace SpringerGeometricComparison
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Lines
open scoped Classical TensorProduct PhaseTwo.ManuscriptPicard.Unipotent
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B} {π : G.Hom H}
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] {p : ℕ} [Fact p.Prime] [CharP K p]

variable (s : ConnectedReductive p G) (t : ConnectedReductive p H)
    (hf : π.pull.toRingHom.Finite)
    (hc : ∀ (T : Type) [CommRing T] [Algebra K T] (z : G.Point T),
      π.point z = 1 → z ∈ Subgroup.center (G.Point T))
    (hi : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
      ((π.scalarExtension L).point (R := L)).range = _root_.commutator ((H.extendField L).Point L))

include s t hf hc hi

theorem geometric : GeometricCover π := by
  refine ⟨s.group,t.group,hf,hc,?_,?_⟩
  · intro L _ _ _
    let := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hs := s.group.extend L
    obtain ⟨_,_,g⟩ := ManuscriptOpposition.geometry hs (s.radical L)
    exact CrossSection.center_torus p hs g
  intro L _ _ _
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have ht := t.group.extend L
  obtain ⟨_,_,g⟩ := ManuscriptOpposition.geometry ht (t.radical L)
  exact CrossSection.image_torus p ht g (hi L)

theorem perfect (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] :
    _root_.commutator ((G.extendField L).Point L) = ⊤ :=
  perfect_quotient (G.restrictPoint L L).symm.toMonoidHom (G.restrictPoint L L).symm.surjective
    ((geometric s t hf hc hi).perfect p L)

/-- Equivalence under precisely the other fields of DerivedIsogeny. -/
theorem derived_iff (ho : p ≠ 2) :
    DerivedIsogeny p π ↔ SimplyConnected (G.extendField (AlgebraicClosure K)) := by
  refine ⟨fun h => (SpringerCoverComparison.categorical h).1,fun h => ?_⟩
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hs := s.group.extend L
  obtain ⟨F,d,_⟩ := ManuscriptOpposition.geometry hs (s.radical L)
  have hp := perfect s t hf hc hi L
  exact ⟨s,t,hf,hc,hi,F,d,(SpringerLegacyRadical.comparison ho hs (s.radical L) hp d).mpr h⟩

theorem picard (ho : p ≠ 2) (h : SimplyConnected (G.extendField (AlgebraicClosure K))) :
    ∃ (_ : IsDomain (Coord p H)),
      Nonempty (Pic (Coord p H) ≃* (connected π hf).scheme.NaturalCharacter) :=
  corollary10_3_unipotent ((derived_iff s t hf hc hi ho).mpr h)

#print axioms perfect
#print axioms derived_iff
#print axioms picard

end SpringerGeometricComparison
