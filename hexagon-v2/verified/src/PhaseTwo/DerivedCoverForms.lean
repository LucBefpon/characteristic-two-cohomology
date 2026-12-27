import PhaseTwo.DerivedCoverTransport

/-!
# Geometric and ground-field forms of the étale covering condition
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open _root_.PhaseTwo.Rep

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : AffineGroup K B} {Z : AffineGroup K C}

open CharTwo.PhaseTwo.AC

def TypeACOnly (G : AffineGroup K A) : Prop := ∀ (F : G.Flag) (d : F.Data), TypeAC d

def EtaleCover (H : AffineGroup K A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
    (X : AffineGroup K R) (π : X.Hom H),
    SchemeCover π ∧ Etale.Certificate π.pull

/-- The cover and its structure morphism are defined over the ground field.
The source is required to be simply connected also over the algebraic closure. -/
def GroundCover (H : AffineGroup K A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
    (X : AffineGroup K R) (π : X.Hom H),
    SchemeCover π ∧ Etale.Certificate π.pull ∧
      SimplyConnected (X.extendField (AlgebraicClosure K))

variable [CharP K 2] [Algebra.FiniteType K A]

def Geometric (red : G.Reductive) : Prop :=
  TypeACOnly G ∧ EtaleCover (Commutator.group red)

def Absolute (red : G.Reductive) : Prop :=
  TypeACOnly (G.extendField (AlgebraicClosure K)) ∧ GroundCover (Commutator.group red)

variable [Algebra.FiniteType K B]

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem SimplyConnected.descend {L : Type} [Field L] [Algebra K L]
    (h : SimplyConnected (G.extendField L)) : SimplyConnected G := by
  intro R _ _ _ X π redX hπ
  obtain ⟨e,he⟩ := h (π.scalarExtension L) (redX.extendField L)
    ((centralIsogeny_extension_iff L π).mpr hπ)
  have hs : Function.Surjective π.pull := by
    intro a
    obtain ⟨b,hb⟩ := e.coordinates.surjective (Scalar.incl K L R a)
    change e.hom.pull b = _ at hb
    rw [he] at hb
    exact (Scalar.Extends.original K L A).range_descend (Scalar.Extends.original K L R)
      π.pull (π.scalarExtension L).pull (extensionMap_right L π.pull) hb
  obtain ⟨u,hu⟩ := tower_iso (Hom.id X) π (fun _ _ e => e) hπ.pull_injective
    (le_antisymm (fun a _ => hs a) (fun a _ => ⟨a,rfl⟩))
  exact ⟨u,hu⟩

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem SchemeCover.descend {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {π : Y.Hom G} (h : SchemeCover (π.scalarExtension L)) : SchemeCover π :=
  ⟨Reductive.descend h.reductive,(centralIsogeny_extension_iff L π).mp h.isogeny,
    h.simply.descend⟩

omit [Algebra.FiniteType K B] [CharP K 2] in
theorem GroundCover.geometric (h : GroundCover G) :
    EtaleCover (G.extendField (AlgebraicClosure K)) := by
  let L := AlgebraicClosure K
  obtain ⟨R,_,_,_,X,π,hπ,he,hs⟩ := h
  exact ⟨_,inferInstance,inferInstance,inferInstance,X.extendField L,π.scalarExtension L,
    ⟨hπ.reductive.extendField L,(centralIsogeny_extension_iff L π).mpr hπ.isogeny,hs⟩,
    (etale_isogeny_extension_iff L π).mpr he⟩

omit [Algebra.FiniteType K B] in
theorem Descent.ground_iff (hd : Descent G) :
    GroundCover G ↔ EtaleCover (G.extendField (AlgebraicClosure K)) := by
  let L := AlgebraicClosure K
  refine ⟨GroundCover.geometric,?_⟩
  rintro ⟨R,_,_,_,X,π,hπ,he⟩
  obtain ⟨S,_,_,_,Z,ρ,e,h⟩ := hd π hπ he
  have he' : π.comp e.inv = ρ.scalarExtension L := by
    rw [← h]
    change (ρ.scalarExtension L).comp (e.hom.comp e.inv) = _
    rw [e.right]
    rfl
  have hs : SchemeCover (ρ.scalarExtension L) := he' ▸ hπ.source e
  have ht : Etale.Certificate (ρ.scalarExtension L).pull := by
    rw [← he']
    exact (etale_of_iso (reverse e)).comp he
  exact ⟨S,inferInstance,inferInstance,inferInstance,Z,ρ,hs.descend,
    (etale_isogeny_extension_iff L ρ).mp ht,hs.simply⟩

end
end PhaseTwo.DerivedCover

