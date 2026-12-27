import PhaseTwo.CoverFullDescent
import PhaseTwo.DerivedCoverSemisimple

/-!
# Existence of the simply connected cover over an arbitrary ground field

For a connected semisimple group, every geometric simply connected
central cover descends. In particular, testing simple connectivity
over the ground field is equivalent to testing it geometrically.
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
open _root_.PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]

theorem Semisimple.exists_geometric [IsAlgClosed K] (h : Semisimple G) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom G), SchemeCover π := by
  obtain ⟨F⟩ := flag_existence K G h.reductive
  obtain ⟨d⟩ := F.data_exists h.reductive
  obtain ⟨B,_,_,_,Y,π,hπ,_,_⟩ := DerivedCover.exists_cover h.reductive d
  let J := _root_.commutator (G.Point K)
  have hi : Function.Injective (Hull.incl J).pull := by
    intro a b he
    apply G.separating_of_smooth h.reductive.smooth
    intro x
    have hx : x ∈ J := by
      dsimp only [J]
      rw [h.perfect]
      exact Subgroup.mem_top _
    exact congrArg (Hull.member J hx).eval he
  obtain ⟨u,_⟩ := tower_iso (Hom.id (Hull.scheme J)) (Hull.incl J) (fun _ _ e => e) hi
    (le_antisymm (fun a _ => Hull.onto J a) (fun a _ => ⟨a,rfl⟩))
  exact ⟨B,inferInstance,inferInstance,inferInstance,Y,u.hom.comp π,hπ.target u⟩

theorem Semisimple.exists_cover (h : Semisimple G) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom G),
      SchemeCover π ∧ SimplyConnected (Y.extendField (AlgebraicClosure K)) := by
  let L := AlgebraicClosure K
  obtain ⟨B,_,_,_,Y,π,hπ⟩ := (h.extendField L).exists_geometric
  have hp := isogeny_perfect hπ.reductive hπ.isogeny (h.extendField L).perfect
  obtain ⟨S,_,_,_,Z,ρ,e,he⟩ := CoverField.descend_perfect hπ hp
  have he' : π.comp e.inv = ρ.scalarExtension L := by
    rw [← he]
    change (ρ.scalarExtension L).comp (e.hom.comp e.inv) = _
    rw [e.right]
    rfl
  have hr : SchemeCover (ρ.scalarExtension L) := he' ▸ hπ.source e
  exact ⟨S,inferInstance,inferInstance,inferInstance,Z,ρ,hr.descend,hr.simply⟩

theorem SimplyConnected.geometric (hs : Semisimple G) (h : SimplyConnected G) :
    SimplyConnected (G.extendField (AlgebraicClosure K)) := by
  let L := AlgebraicClosure K
  obtain ⟨B,_,_,_,Y,π,hπ,hY⟩ := hs.exists_cover
  obtain ⟨e,he⟩ := h π hπ.reductive hπ.isogeny
  have hc : π.ClosedImmersion := by
    rw [← he]
    exact e.coordinates.surjective
  have ho := CharTwo.AstraSprint.closed_base_change (ι := π) hc L
  have hi := ((centralIsogeny_extension_iff L π).mpr hπ.isogeny).pull_injective
  obtain ⟨u,_⟩ := tower_iso (Hom.id (Y.extendField L)) (π.scalarExtension L)
    (fun _ _ eq => eq) hi (le_antisymm (fun a _ => ho a) (fun a _ => ⟨a,rfl⟩))
  exact hY.iso u

theorem simplyConnected_geometric_iff (hs : Semisimple G) :
    SimplyConnected G ↔ SimplyConnected (G.extendField (AlgebraicClosure K)) :=
  ⟨SimplyConnected.geometric hs,SimplyConnected.descend⟩

theorem derived_exists_cover (red : G.Reductive) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B) (_ : Algebra.FiniteType K B)
      (Y : AffineGroup K B) (π : Y.Hom (Commutator.group red)), SchemeCover π := by
  let := Commutator.finite red
  obtain ⟨B,_,_,_,Y,π,hπ,_⟩ := (commutator_semisimple red).exists_cover
  exact ⟨B,inferInstance,inferInstance,inferInstance,Y,π,hπ⟩

end
end PhaseTwo.DerivedCover
