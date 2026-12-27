import CharTwo.BarFunctorMap
import CharTwo.ChangeCoordinates

/-!
# Arbitrarily chosen coordinates before and after a field extension

The chart after extension may be any representation of the extended
set-valued functor. Its group is canonically isomorphic to the ordinary
scalar extension. The isomorphisms are natural in every transformation
of the original group functors.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {F H J : GroupFunctor K}
    (L : Type) [Field L] [Algebra K L]

namespace GroupFunctor.Coordinates
variable (P : F.Coordinates A) (Q : H.Coordinates B)

theorem change_natural {D : Type} [CommRing D] [Algebra K D] (R : F.Coordinates D) (U : H.Coordinates C) (t : F.Hom H) :
    (R.induced U t).comp (P.change R).hom = (Q.change U).hom.comp (P.induced Q t) := by
  apply AffineGroup.Hom.generic_ext
  apply (U.points A).injective
  let x := P.groupScheme.generic
  change U.points A ((R.induced U t).point ((P.change R).hom.point x)) =
    U.points A ((Q.change U).hom.point ((P.induced Q t).point x))
  rw [R.induced_point,P.change_points,Q.change_points,P.induced_point]

theorem change_trans (R : F.Coordinates B) (U : F.Coordinates C) :
    (R.change U).hom.comp (P.change R).hom = (P.change U).hom := by
  apply AffineGroup.Hom.generic_ext
  apply (U.points A).injective
  let x := P.groupScheme.generic
  change U.points A ((R.change U).hom.point ((P.change R).hom.point x)) =
    U.points A ((P.change U).hom.point x)
  rw [R.change_points,P.change_points,P.change_points]

variable {G : AffineGroup K A} {P}

def Realizes.changeTo (hg : P.Realizes G) (R : F.Coordinates B) : R.groupScheme.Isomorphism G := by
  rw [hg.unique]
  exact R.change P

theorem Realizes.changeTo_points (hg : P.Realizes G) (R : F.Coordinates B)
    {D : Type} [CommRing D] [Algebra K D] (x : R.groupScheme.Point D) :
    hg.equiv D ((hg.changeTo R).hom.point x) = R.points D x := by
  have h : G = P.groupScheme := hg.unique
  subst G
  exact R.change_points P x

theorem Realizes.natural_changeTo {Q : H.Coordinates B} {D : AffineGroup K B}
    {M N : Type} [CommRing M] [Algebra K M] [CommRing N] [Algebra K N]
    (hg : P.Realizes G) (hd : Q.Realizes D) (X : F.Coordinates M) (Y : H.Coordinates N)
    (t : F.Hom H) (f : G.Hom D) (ht : ∀ {R : Type} [CommRing R] [Algebra K R] (x : G.Point R),
      hd.equiv R (f.point x) = t.app R (hg.equiv R x)) :
    f.comp (hg.changeTo X).hom = (hd.changeTo Y).hom.comp (X.induced Y t) := by
  apply AffineGroup.Hom.generic_ext
  apply (hd.equiv M).injective
  let x := X.groupScheme.generic
  exact ((ht ((hg.changeTo X).hom.point x)).trans
    (congrArg (t.app M) (hg.changeTo_points X x))).trans
      ((hd.changeTo_points Y ((X.induced Y t).point x)).trans (X.induced_point Y t x)).symm

variable (P) {D E : Type} [CommRing D] [Algebra L D] [CommRing E] [Algebra L E]
    (X : (F.baseChange L).Coordinates D) (Y : (H.baseChange L).Coordinates E)

def extendedIso : X.groupScheme.Isomorphism (P.groupScheme.extendField L) :=
  (P.realizes_baseChange L).changeTo X

theorem extendedIso_points {R : Type} [CommRing R] [Algebra L R] (x : X.groupScheme.Point R) :
    P.basePoints L R ((P.extendedIso L X).hom.point x) = X.points R x :=
  (P.realizes_baseChange L).changeTo_points X x

theorem extendedIso_natural (t : F.Hom H) :
    ((P.induced Q t).scalarExtension L).comp (P.extendedIso L X).hom =
      (Q.extendedIso L Y).hom.comp (X.induced Y (t.baseChange L)) :=
  (P.realizes_baseChange L).natural_changeTo (Q.realizes_baseChange L) X Y
    (t.baseChange L) ((P.induced Q t).scalarExtension L) (fun x => P.induced_basePoints L Q t x)

include P X in
theorem extended_finite [Algebra.FiniteType K A] : Algebra.FiniteType L D := by
  exact (Algebra.FiniteType.baseChange (R := K) (A := A) L).equiv (P.extendedIso L X).coordinates

end GroupFunctor.Coordinates

end
end CharTwo
