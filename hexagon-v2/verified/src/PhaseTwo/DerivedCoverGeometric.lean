import PhaseTwo.DerivedCoverForms

/-!
# The full geometric criterion for simply connected covers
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

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

open CharTwo.PhaseTwo.AC CharTwo.ExtensionA204.IntegrationDischarge

theorem EtaleCover.iso [Algebra.FiniteType K B] (h : EtaleCover G)
    (e : G.Isomorphism Y) : EtaleCover Y := by
  obtain ⟨R,_,_,_,X,π,hπ,he⟩ := h
  exact ⟨R,inferInstance,inferInstance,inferInstance,X,e.hom.comp π,hπ.target e,
    he.comp (etale_of_iso e)⟩

theorem EtaleCover.iso_iff [Algebra.FiniteType K B] (e : G.Isomorphism Y) :
    EtaleCover G ↔ EtaleCover Y := ⟨fun h => h.iso e,fun h => h.iso (reverse e)⟩

theorem hull_iff (red : G.Reductive) :
    TypeACOnly G ∧ EtaleCover (Hull.scheme (_root_.commutator (G.Point K))) ↔
      TypeACEtaleCover red := by
  constructor
  · rintro ⟨h,_,_,_,_,_,_,hπ,he⟩ F d
    exact ⟨h F d,(hπ.etale_iff red d).mp he⟩
  intro h
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨R,_,_,_,X,π,hπ,_,he⟩ := exists_cover red d
  exact ⟨fun F d => (h F d).1,R,inferInstance,inferInstance,inferInstance,X,π,hπ,
    he.mpr (h F d).2⟩

/-- The two definitions of the derived subgroup agree over an algebraically
closed field, compatibly with the given ambient group. -/
theorem hull_iso (red : G.Reductive) :
    ∃ e : (Hull.scheme (_root_.commutator (G.Point K))).Isomorphism (Commutator.group red),
      (Commutator.incl red).comp e.hom = Hull.incl (_root_.commutator (G.Point K)) := by
  let H := _root_.commutator (G.Point K)
  have hh : (Hull.incl H).ClosedImmersion := Hull.onto H
  obtain ⟨u,v,h,_,hl,hr⟩ := hh.unique_of_range (Commutator.closed red) (by
    intro S _ _
    apply Subgroup.ext
    intro x
    rw [Hull.points,Commutator.points,Commutator.ideal_hull (G.separating_of_smooth red.smooth)]
    rfl)
  exact ⟨⟨u,v,hl,hr⟩,h⟩

theorem geometric_iff (red : G.Reductive) :
    Geometric red ↔ TypeACEtaleCover red := by
  let := Commutator.finite red
  obtain ⟨e,_⟩ := hull_iso red
  rw [Geometric,← EtaleCover.iso_iff e,hull_iff red]

end
end PhaseTwo.DerivedCover

