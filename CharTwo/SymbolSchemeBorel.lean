import CharTwo.SymbolSchemeSolvable

/-!
# Borel subgroups as affine subgroup schemes

The order on subgroups is containment of images over *all* algebras.
For a closed immersion this is equivalent to a factorization of the
given morphism. Over an algebraically closed field, the maximal closed,
connected, solvable, reduced subgroups are precisely the Borels used
by the root and weight constructions.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {G : AffineGroup K A} {D : AffineGroup K B} {E : AffineGroup K C}

namespace Hom

def Contained (f : D.Hom G) (g : E.Hom G) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S],
    (f.point (R := S)).range ≤ (g.point (R := S)).range

theorem contained_iff_factor (f : D.Hom G) {g : E.Hom G} (hg : g.ClosedImmersion) :
    f.Contained g ↔ ∃! i : D.Hom E, g.comp i = f := by
  refine ⟨fun h => hg.factor f (h B ⟨D.generic,rfl⟩),?_⟩
  rintro ⟨i,rfl,_⟩ S _ _ _ ⟨x,rfl⟩
  exact ⟨i.point x,rfl⟩

structure ClosedSolvable (f : D.Hom G) : Prop where
  closed : f.ClosedImmersion
  reduced : IsReduced B
  connected : D.SchemeConnected
  solvable : D.SchemeSolvable

structure SchemeBorel (f : D.Hom G) : Prop extends f.ClosedSolvable where
  maximal : ∀ {C : Type} [CommRing C] [Algebra K C] (E : AffineGroup K C) (g : E.Hom G),
    g.ClosedSolvable → f.Contained g →
    ∀ (S : Type) [CommRing S] [Algebra K S], (g.point (R := S)).range = (f.point (R := S)).range

variable [IsAlgClosed K] [Algebra.FiniteType K A] {f : D.Hom G} {g : E.Hom G}

theorem ClosedImmersion.contained_iff_ground [IsReduced B] (hf : f.ClosedImmersion)
    (hg : g.ClosedImmersion) :
    f.Contained g ↔ (f.point (R := K)).range ≤ (g.point (R := K)).range := by
  refine ⟨fun h => h K,fun h S _ _ => ?_⟩
  rw [hf.point_range S]
  exact hg.equations.hull_le h S

theorem ClosedImmersion.solvableConnected_iff [IsReduced B] (hf : f.ClosedImmersion) :
    f.ClosedSolvable ↔ G.SolvableConnected (f.point (R := K)).range := by
  constructor
  · intro h
    exact ⟨hf.image_closed,hf.connected_iff.mp h.connected,hf.solvable_iff.mp h.solvable⟩
  rintro ⟨_,hc,hs⟩
  exact ⟨hf,inferInstance,hf.connected_iff.mpr hc,hf.solvable_iff.mpr hs⟩

theorem ClosedSolvable.ground (h : f.ClosedSolvable) :
    G.SolvableConnected (f.point (R := K)).range := by
  let := h.reduced
  exact h.closed.solvableConnected_iff.mp h

theorem ClosedSolvable.smooth [CharP K 2] (h : f.ClosedSolvable) : D.Smooth := by
  let := h.closed.finite_type
  let := h.reduced
  intro R S _ _ _ _ p
  exact h.connected.smooth p

theorem SchemeBorel.ground (h : f.SchemeBorel) : G.Borel (f.point (R := K)).range := by
  let := h.reduced
  refine ⟨h.toClosedSolvable.ground,fun H hH le => ?_⟩
  let := Hull.domain H hH.2.1
  have hc : (Hull.incl H).ClosedImmersion := Hull.onto H
  have hs := hc.solvableConnected_iff.mpr (by rw [Hull.rational H hH.1]; exact hH)
  have ht := (h.closed.contained_iff_ground hc).mpr (by rw [Hull.rational H hH.1];exact le)
  rw [←Hull.rational H hH.1]
  exact h.maximal _ _ hs ht K

theorem schemeBorel_iff (f : D.Hom G) :
    f.SchemeBorel ↔ f.ClosedImmersion ∧ IsReduced B ∧ G.Borel (f.point (R := K)).range := by
  refine ⟨fun h => ⟨h.closed,h.reduced,h.ground⟩,?_⟩
  rintro ⟨hf,hr,hb⟩
  refine ⟨hf.solvableConnected_iff.mpr hb.1,?_⟩
  intro C _ _ E g h le S _ _
  let := h.reduced
  rw [h.closed.point_range S,hf.point_range S,hb.2 _ h.ground (le K)]

theorem SchemeBorel.identified (h : f.SchemeBorel) :
    let U := (f.point (R := K)).range
    ∃ (u : D.Hom (Hull.scheme U)) (v : (Hull.scheme U).Hom D),
      (Hull.incl U).comp u = f ∧ f.comp v = Hull.incl U ∧
        v.comp u = id D ∧ u.comp v = id (Hull.scheme U) := by
  let := h.reduced
  let := h.closed.finite_type
  exact h.closed.isomorphic_hull D.separating_of_reduced

end Hom

theorem Borel.scheme [IsAlgClosed K] [Algebra.FiniteType K A] {H : Subgroup (G.Point K)}
    (h : G.Borel H) : (Hull.incl H).SchemeBorel := by
  let := Hull.domain H h.1.2.1
  exact (Hom.schemeBorel_iff _).mpr ⟨Hull.onto H,inferInstance,by rw [Hull.rational H h.1.1];exact h⟩

end
end CharTwo.AffineGroup
