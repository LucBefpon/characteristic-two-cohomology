import Char2AtlasComparison

/-!
Direct applications of the numbered release results. The release evidence
is retained alongside the new conclusions in the concrete Zariski model.
-/
namespace Char2Atlas
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData
open PhaseTwo.Orbit
open PhaseTwo.ManuscriptEmbedding
noncomputable section
set_option autoImplicit false

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {F : G.Flag}
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem lemma8_1 (red : G.Reductive) (d : F.Data) :
    ∃ (p : d.RootGroups) (j : Untwist K G.T →ₐ[K] A)
      (C : Untwist K G.T →+ Untwist K G.T),
      PhaseTwo.Trace.Chart p (G.tateUntwist red.smooth) j ∧
      Atlas.Splitting d (G.tateUntwist red.smooth) C ∧
      Simultaneous red d (G.tateUntwist red.smooth) C := by
  obtain ⟨p, j, C, ht, h⟩ := Atlas.lemma8_1 red d
  exact ⟨p, j, C, ht, h, simultaneous red h⟩

def OrbitComparison (red : G.Reductive) (d : F.Data) (X : G.AlgebraAction R) : Prop :=
  (∃ C : R →+ R, Atlas.Splitting d X C ∧ Simultaneous red d X C) ∧
    Atlas.Closures X ∧ Atlas.Global X ∧ OrbitResults red X

theorem of_conclusion (red : G.Reductive) {d : F.Data} {X : G.AlgebraAction R}
    (h : Atlas.Conclusion d X) : OrbitComparison red d X := by
  obtain ⟨⟨C, hs⟩, hc, hg⟩ := h
  exact ⟨⟨C, hs, simultaneous red hs⟩, hc, hg, orbit_results red hc hg⟩

theorem theorem8_6 (red : G.Reductive) (d : F.Data) (x : Null G) :
    OrbitComparison red d (firstUntwist (lieAct red x) red.smooth) ∧
    OrbitComparison red d (firstUntwist (groupAction red x) red.smooth) := by
  obtain ⟨hl, hg⟩ := Atlas.theorem8_6 red d x
  exact ⟨of_conclusion red hl, of_conclusion red hg⟩

end
end Char2Atlas
