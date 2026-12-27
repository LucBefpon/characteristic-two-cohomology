import PhaseTwo.ManuscriptPicardGraded
import PhaseTwo.ManuscriptPicardSplit
import PhaseTwo.ManuscriptStabilizerFractions
import PhaseTwo.RepRootPoint

/-!
# Trivializing matrices on the reduced orbit cover

The map from the Lie invariant algebra takes a square root after
pullback along the orbit map. It is a ring map, with the inverse
Frobenius on scalars. All normalized group functions are in its
image. The two matrix factors thus have regular squares on the
ordinary orbit closure.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood

variable {A : Type} [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.ManuscriptOrbit.Double _root_.PhaseTwo.ManuscriptStabilizer

variable (e : lieRing red x ≃ₐ[K] groupRing red x)

def sectionMap : lieRing red x →+* A :=
  (rootPull (groupAction red x) (groupPoint red x) red.smooth).toRingHom.comp
    ((Untwist.of K (groupRing red x)).toRingHom.comp e.toRingHom)

theorem section_sq (b : lieRing red x) :
    sectionMap e b ^ 2 = (groupAction red x).orbitAt (groupPoint red x) (e b).val :=
  rootPull_sq red.smooth (Untwist.of K _ (e b))

theorem section_injective : Function.Injective (sectionMap e) := by
  intro b c h
  have he := congrArg (fun a : A => a^2) h
  rw [section_sq,section_sq] at he
  exact e.injective (Subtype.ext ((restriction_and_images red x).2.2.2.injective he))

theorem lifts : ∃ ι : orbit_normal red x →+* lieRing red x,
    ∀ u : orbit_normal red x, sectionMap e (ι u) = u.val := by
  let := red.domain
  let := G.coordinate_char
  have h (u : orbit_normal red x) : ∃ b, sectionMap e b = u.val := by
    have eq := (restriction_and_images red x).2.2.2.equality
    rw [← first_eq_lie] at eq
    have hp : u.val ^ 2 ∈ squareSet (G.rightInvariants ((groupAction red x).stabilizer
        (groupPoint red x))) := ⟨_,u.property.1,rfl⟩
    rw [← eq] at hp
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,rfl⟩ := e.surjective a
    refine ⟨b,?_⟩
    apply frobenius_inj A 2
    change sectionMap e b ^ 2 = u.val ^ 2
    rw [section_sq]
    exact ha
  choose ι hι using h
  let m : orbit_normal red x →+* lieRing red x :=
    { toFun := ι
      map_zero' := section_injective e (by rw [hι,map_zero]; rfl)
      map_one' := section_injective e (by rw [hι,map_one]; rfl)
      map_add' u v := section_injective e (by rw [hι,map_add,hι,hι]; rfl)
      map_mul' u v := section_injective e (by rw [hι,map_mul,hι,hι]; rfl) }
  exact ⟨m,hι⟩

def RegularSquare (red : G.Reductive) (x : Null G) (a : A) : Prop :=
  ∃ b : G.Involutions, groupPull red x b = a ^ 2

theorem section_regular (b : lieRing red x) : RegularSquare red x (sectionMap e b) := by
  obtain ⟨c,hc⟩ := (group_model red x).onto (e b).val
  refine ⟨c,?_⟩
  rw [section_sq,← pulled,hc]
  rfl

omit [Algebra K R] in
theorem factors (red : G.Reductive) (x : Null G)
    {I J : Submodule R L} (h : I*J = 1) (f : R →+* orbit_normal red x) :
    ∃ (u : I → A) (v : J → A), (∀ i, RegularSquare red x (u i)) ∧
      (∀ j, RegularSquare red x (v j)) ∧ ∀ i j, (f (pair h i j)).val = u i * v j := by
  obtain ⟨e,he,_⟩ := unique_restriction red x
  obtain ⟨ι,hι⟩ := lifts e
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨_,⟨_,hl,_⟩,_⟩ := paired_face.{0} red d x
  let := hl.ring.domain
  let := hl.ring.normal
  obtain ⟨u,v,hv⟩ := split (gradingMap (ordinary red x)) (grading_one _) (graded_zero red x)
    h (ι.comp f)
  refine ⟨fun i => sectionMap e (u i),fun j => sectionMap e (v j),
    fun i => section_regular e _,fun j => section_regular e _,?_⟩
  intro i j
  rw [← map_mul,← hv,RingHom.comp_apply,hι]

end PhaseTwo.ManuscriptPicard
