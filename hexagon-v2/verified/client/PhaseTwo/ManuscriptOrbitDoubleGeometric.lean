import PhaseTwo.ManuscriptOrbitDoubleBase
import PhaseTwo.ManuscriptOrbitDoubleFamily

/-!
# Geometric ring properties for the two possible height fibers

For any algebraically closed extension, the same reductive group and
orbit over the extension give the unfiltered and associated graded rings
after scalar extension. In particular a rational choice of a flag over
a residue field is unnecessary.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep

open _root_.PhaseTwo.OrbitField _root_.PhaseTwo.OrbitGroundFace
open _root_.PhaseTwo.HeightGraded _root_.PhaseTwo.HeightField
open _root_.PhaseTwo.FrobeniusAction

def graded (red : G.Reductive) (d : F.Data) (x : Null G) :
    Untwist K (geoFil red x).Gr ≃ₐ[K] d.GrW (firstUntwist (lieAct red x) red.smooth) :=
  heightEquiv red d (onLieRing red x) (first_factors (lieAct red x) red.smooth)

theorem geometric_height (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive) (x : Null G) :
    ∃ (y : Null (G.extendField L)) (i : lieRing red x →+* lieRing (red.extendField L) y),
      Base (geoFil red x) (geoFil (red.extendField L) y) i := by
  obtain ⟨y,c⟩ := cone_rational L red (coneEval x.val x.property)
  have hi : ideal (G.coneAction red.smooth) (coneEval x.val x.property) = coneIdeal x := by
    have m := cone_model red.smooth x.property
    ext b
    change (G.coneAction red.smooth).orbitAt (coneEval x.val x.property) b = 0 ↔ _
    rw [← compare_pull (G.separating_of_smooth red.smooth) m.equiv m.base b,
      map_eq_zero_iff _ m.inj]
    exact quotient_zero x.property b
  rw [hi] at c
  have ha : c.presentation.action = lieAct red x :=
    AlgebraAction.equal_of_coaction
      (c.presentation.action_unique (lieAct red x) (cone_model red.smooth x.property).equiv).symm
  have h : ∃ i : c.presentation.action.firstInvariants →+* lieRing (red.extendField L) y,
      Base (half (height red (firstAction c.presentation.action red.smooth)))
        (geoFil (red.extendField L) y) i := by
    refine ⟨c.scalar,?_⟩
    rw [AlgebraAction.equal_of_inclusion (first_equivariant c.presentation.action red.smooth)
      c.inclusion]
    exact cone_geom c
  rw [ha] at h
  exact ⟨y,h⟩

theorem geometric (red : G.Reductive) (x : Null G) :
    Geometric K (lieRing red x) ∧ Geometric K (Untwist K (lieRing red x)) ∧
      Geometric K (Untwist K (geoFil red x).Gr) := by
  have h (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] :
      Properties L (L ⊗[K] lieRing red x) ∧
      Properties L (L ⊗[K] Untwist K (lieRing red x)) ∧
      Properties L (L ⊗[K] Untwist K (geoFil red x).Gr) := by
    obtain ⟨y,i,b⟩ := geometric_height L red x
    let r := red.extendField L
    obtain ⟨F⟩ := flag_existence L _ r
    obtain ⟨d⟩ := F.data_exists r
    obtain ⟨J,⟨hj,hl,_⟩,_⟩ := paired_face.{0} r d y
    obtain ⟨rows⟩ := hl.graded
    exact ⟨(Properties.fromRegular hl.ring).of_equiv b.scalar.equiv,
      (filtered r hj (compare rows)).of_equiv (untwist_scalar b.scalar).equiv,
      (sections r hj).of_equiv ((untwist_scalar b.extends_theta).equiv.trans
        ((graded r d y).trans rows.equiv))⟩
  exact ⟨fun L _ _ _ _ => (h L).1,fun L _ _ _ _ => (h L).2.1,fun L _ _ _ _ => (h L).2.2⟩

theorem geometric_graded (red : G.Reductive) (d : F.Data) (x : Null G) :
    Geometric K (d.GrW (firstUntwist (lieAct red x) red.smooth)) :=
  (geometric red x).2.2.of_equiv (graded red d x).symm

end PhaseTwo.ManuscriptOrbit.Double
