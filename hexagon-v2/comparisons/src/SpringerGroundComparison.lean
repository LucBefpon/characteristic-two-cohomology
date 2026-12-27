import SpringerOddEffective
import SpringerGeometricComparison

/-!
# Ground-field and geometric categorical simple connectivity in odd characteristic

Use a descended geometric cover to test the ground condition itself.
The comparison only needs the perfect reductive hypotheses on the
algebraic closure. For a derived isogeny these are consequences of
the other presentation fields.
-/
noncomputable section
namespace SpringerGroundComparison
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo _root_.PhaseTwo.CoverTwist _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptDetect _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Lines _root_.PhaseTwo.Rep
open scoped Classical TensorProduct PhaseTwo.ManuscriptPicard.Unipotent
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {H : AffineGroup K B} {Y : AffineGroup K C} {π : G.Hom H}

def trivial (G : AffineGroup K A) : Transport (AlgEquiv.refl : K ≃ₐ[K] K) G G where
  ring := RingEquiv.refl A
  scalar := fun _ => rfl
  product := by
    intro R S _ _ _ _ v hv x y
    let f : R →ₐ[K] S := { v.toRingHom with commutes' := hv }
    exact map_mul (Point.extend f) x y

def along (e : G.Isomorphism Y) : Transport (AlgEquiv.refl : K ≃ₐ[K] K) G Y :=
  (trivial G).change (reverse e)

theorem source (hπ : SchemeCover π) (e : G.Isomorphism Y) : SchemeCover (π.comp e.inv) := by
  have he : (along e).map (trivial H) π = π.comp e.inv := Hom.ext (AlgHom.ext fun _ => rfl)
  rw [←he]
  exact (along e).cover (trivial H) hπ

variable [Algebra.FiniteType K A] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem exists_scheme_cover (ho : p ≠ 2)
    (hs : SmoothConnected (G.extendField (AlgebraicClosure K)))
    (rad : Radical p (G.extendField (AlgebraicClosure K)))
    (hp : _root_.commutator ((G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)) = ⊤) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom G),
      SchemeCover π ∧ SimplyConnected (Y.extendField (AlgebraicClosure K)) := by
  let L := AlgebraicClosure K
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨B,_,_,_,Y,π,hπ,_,hy,_⟩ := SpringerGeometricConstruction.exists_cover ho hs rad hp
  obtain ⟨R,_,_,_,Z,ρ,e,he⟩ := SpringerOddEffective.descend ho rad hπ hy
  have hr : SchemeCover (ρ.scalarExtension L) := by
    have he' : π.comp e.inv = ρ.scalarExtension L := by
      rw [←he]
      change (ρ.scalarExtension L).comp (e.hom.comp e.inv) = _
      rw [e.right]
      rfl
    rw [←he']
    exact source hπ e
  exact ⟨R,inferInstance,inferInstance,inferInstance,Z,ρ,hr.descend,hr.simply⟩

theorem ground_iff (ho : p ≠ 2) (hs : SmoothConnected (G.extendField (AlgebraicClosure K)))
    (rad : Radical p (G.extendField (AlgebraicClosure K)))
    (hp : _root_.commutator ((G.extendField (AlgebraicClosure K)).Point (AlgebraicClosure K)) = ⊤) :
    SimplyConnected G ↔ SimplyConnected (G.extendField (AlgebraicClosure K)) := by
  refine ⟨fun h => ?_,SimplyConnected.descend⟩
  obtain ⟨B,_,_,_,Y,π,hπ,hy⟩ := exists_scheme_cover ho hs rad hp
  obtain ⟨e,he⟩ := h π hπ.reductive hπ.isogeny
  let L := AlgebraicClosure K
  have hc : π.ClosedImmersion := by
    rw [←he]
    exact e.coordinates.surjective
  have ho := CharTwo.AstraSprint.closed_base_change (ι := π) hc L
  have hi := ((centralIsogeny_extension_iff L π).mpr hπ.isogeny).pull_injective
  obtain ⟨u,_⟩ := tower_iso (Hom.id (Y.extendField L)) (π.scalarExtension L)
    (fun _ _ eq => eq) hi (le_antisymm (fun a _ => ho a) (fun a _ => ⟨a,rfl⟩))
  exact (along u).simply hy

variable [Algebra.FiniteType K B] (s : ConnectedReductive p G) (t : ConnectedReductive p H)
    (hf : π.pull.toRingHom.Finite)
    (hc : ∀ (T : Type) [CommRing T] [Algebra K T] (z : G.Point T),
      π.point z = 1 → z ∈ Subgroup.center (G.Point T))
    (hi : ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
      ((π.scalarExtension L).point (R := L)).range = _root_.commutator ((H.extendField L).Point L))

include s t hf hc hi

theorem derived_iff (ho : p ≠ 2) : DerivedIsogeny p π ↔ SimplyConnected G := by
  let L := AlgebraicClosure K
  exact (SpringerGeometricComparison.derived_iff s t hf hc hi ho).trans
    (ground_iff ho (s.group.extend L) (s.radical L)
      (SpringerGeometricComparison.perfect s t hf hc hi L)).symm

theorem picard (ho : p ≠ 2) (h : SimplyConnected G) :
    ∃ (_ : IsDomain (Coord p H)),
      Nonempty (Pic (Coord p H) ≃* (connected π hf).scheme.NaturalCharacter) :=
  corollary10_3_unipotent ((derived_iff s t hf hc hi ho).mpr h)

#print axioms source
#print axioms exists_scheme_cover
#print axioms ground_iff
#print axioms derived_iff
#print axioms picard
end SpringerGroundComparison
