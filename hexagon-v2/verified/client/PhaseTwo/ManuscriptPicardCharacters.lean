import PhaseTwo.ManuscriptOrbitTranslationScheme
import PhaseTwo.ManuscriptOrbitLieMinus

/-!
# Functorial characters of the translation subgroup

On a possibly nonreduced affine group we use invertible group-like
coordinates. Their evaluation on all test algebras gives precisely
the natural multiplicative characters.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

theorem group_like (a : A) (he : Y.ε a = 1)
    (hm : ∀ (R : Type) [CommRing R] [Algebra K R] (g h : Y.Point R),
      (g*h).eval a = g.eval a * h.eval a) : Y.GroupLike a := by
  have ho (R : Type) [CommRing R] [Algebra K R] : (1 : Y.Point R).eval a = 1 := by
    rw [Point.one_eval,he,map_one]
  let χ : Y.NaturalCharacter := {
    hom R _ _ := {
      toFun g := ⟨g.eval a,g⁻¹.eval a,by rw [← hm,mul_inv_cancel,ho],by rw [← hm,inv_mul_cancel,ho]⟩
      map_one' := Units.ext (ho R)
      map_mul' g h := Units.ext (hm R g h) }
    natural _ _ := Units.ext rfl }
  exact χ.groupLike_universal

def Characters (Y : AffineGroup K A) : Subgroup Aˣ where
  carrier := {u | Y.GroupLike u.val}
  one_mem' := ⟨map_one _,map_one _⟩
  mul_mem' := by
    intro u v hu hv
    change Y.GroupLike u.val at hu
    change Y.GroupLike v.val at hv
    change Y.GroupLike (u.val*v.val)
    exact ⟨by rw [map_mul,hu.one,hv.one,one_mul],by rw [map_mul,hu.mul,hv.mul,tmul_mul_tmul]⟩
  inv_mem' := by
    intro u hu
    change Y.GroupLike u.val at hu
    change Y.GroupLike (u⁻¹).val
    apply group_like
    · have h := congrArg Y.ε u.val_inv
      rwa [map_mul,hu.one,one_mul,map_one] at h
    intro R _ _ g h
    apply (u.isUnit.map (g*h).eval).mul_right_inj.mp
    rw [← map_mul,Units.mul_inv,map_one,hu.eval_mul,mul_mul_mul_comm,
      ← map_mul,← map_mul,Units.mul_inv,map_one,map_one,mul_one]

def ofCharacter (χ : Y.NaturalCharacter) : Characters Y :=
  ⟨χ.hom A Y.generic,χ.groupLike_universal⟩

theorem ofCharacter_apply (χ : Y.NaturalCharacter) (g : Y.Point R) :
    g.eval (ofCharacter χ).val.val = (χ.hom R g : R) := (χ.evaluate _).symm

theorem charExt {u v : Characters Y} (h : u.val.val = v.val.val) : u = v :=
  Subtype.ext (Units.ext h)

theorem character_group (u : Characters Y) : Y.GroupLike u.val.val := u.property

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

namespace Label

variable (m : Mark red redY π x y F w)

abbrev T := m.equations.scheme
abbrev X := Characters (T m)
abbrev source (red : G.Reductive) (π : Y.Hom G) (x : Null G) := (fiber red π x).scheme
abbrev Z (red : G.Reductive) (redY : Y.Reductive) (π : Y.Hom G) (x : Null G) (y : Null Y) :=
  shift (fiber red π x).incl (expPoint redY y).val

theorem in_torus (g : (T m).Point R) :
    ∃ t : Fin F.rank → Rˣ, F.T.splitMap.hom R t = m.equations.incl.point g := by
  have hz : m.equations.incl.point g ∈ minus π F w R := by
    change _ ∈ m.equations.points R
    rw [← m.equations.range]
    exact ⟨g,rfl⟩
  obtain ⟨_,t,_,he⟩ := (minus_iff π F w _).mp hz
  exact ⟨t,he⟩

theorem restricted_group (i : F.P) :
    (T m).GroupLike (m.equations.incl.pull (F.T.charLift i)) := by
  apply group_like
  · have h := congrArg (fun t : Y.Point K => t.eval (F.T.charLift i))
      (map_one (m.equations.incl.point (R := K)))
    change (1 : (T m).Point K).eval (m.equations.incl.pull (F.T.charLift i)) =
      (1 : Y.Point K).eval (F.T.charLift i) at h
    rw [Point.one_eval,Point.one_eval,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,
      F.T.charLift_origin] at h
    exact h
  intro R _ _ g h
  change (m.equations.incl.point (g*h)).eval (F.T.charLift i) =
    (m.equations.incl.point g).eval (F.T.charLift i) *
      (m.equations.incl.point h).eval (F.T.charLift i)
  obtain ⟨s,hs⟩ := in_torus m g
  obtain ⟨t,ht⟩ := in_torus m h
  rw [map_mul,← hs,← ht,← map_mul,ManuscriptOrbit.LieTranslation.character_value,
    ManuscriptOrbit.LieTranslation.character_value,ManuscriptOrbit.LieTranslation.character_value,
    ringCharacter_mul,Units.val_mul]

def restrict (i : F.P) : X m := ofCharacter (restricted_group m i).functorial

theorem restrict_val (i : F.P) :
    (restrict m i).val.val = m.equations.incl.pull (F.T.charLift i) := rfl

end Label
end PhaseTwo.ManuscriptPicard
