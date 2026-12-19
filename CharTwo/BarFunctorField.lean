import CharTwo.GroupFunctorHom
import CharTwo.ScalarGroup

/-!
# Extension of a group functor to a field extension

This is precomposition with restriction of scalars on test algebras.
The K-algebra structure on a test L-algebra is the one induced by K → L.
No representing algebra is used to define the extended functor.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {F H J : GroupFunctor K}
    (L : Type) [Field L] [Algebra K L]

namespace GroupFunctor

def baseChange (F : GroupFunctor K) : GroupFunctor L where
  obj R _ _ :=
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    F.obj R
  group R _ _ :=
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    F.group R
  map := by
    intro R S _ _ _ _ f
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    let _ : Algebra K S := Algebra.compHom S (algebraMap K L)
    let _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let _ : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact F.map (f.restrictScalars K)
  id := by
    intro R _ _ x
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    exact F.id R x
  comp := by
    intro R S T _ _ _ _ _ _ f g x
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    let _ : Algebra K S := Algebra.compHom S (algebraMap K L)
    let _ : Algebra K T := Algebra.compHom T (algebraMap K L)
    let _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let _ : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let _ : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact F.comp (f.restrictScalars K) (g.restrictScalars K) x

def Hom.baseChange (t : F.Hom H) : (F.baseChange L).Hom (H.baseChange L) where
  app R _ _ :=
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    t.app R
  natural := by
    intro R S _ _ _ _ f x
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    let _ : Algebra K S := Algebra.compHom S (algebraMap K L)
    let _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let _ : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact t.natural (f.restrictScalars K) x

theorem Hom.baseChange_id (F : GroupFunctor K) :
    (Hom.id F).baseChange L = Hom.id (F.baseChange L) := rfl

theorem Hom.baseChange_comp (u : H.Hom J) (t : F.Hom H) :
    (u.comp t).baseChange L = (u.baseChange L).comp (t.baseChange L) := rfl

namespace Coordinates
variable (P : F.Coordinates A)

def baseChange : (F.baseChange L).Coordinates (L ⊗[K] A) where
  chart R _ _ :=
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    let _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    (Scalar.along L).symm.trans (P.chart R)
  natural := by
    intro R S _ _ _ _ f x
    let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
    let _ : Algebra K S := Algebra.compHom S (algebraMap K L)
    let _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let _ : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact P.natural (f.restrictScalars K) (Scalar.restrict L x)

theorem realizes_baseChange :
    (P.baseChange L).Realizes (P.groupScheme.extendField L) := by
  intro R _ _ x y
  let _ : Algebra K R := Algebra.compHom R (algebraMap K L)
  let _ : IsScalarTower K L R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact map_mul ((P.groupScheme.restrictPoint L R).trans (P.points R)) x y

theorem reconstruct_baseChange : (P.baseChange L).groupScheme = P.groupScheme.extendField L :=
  (P.realizes_baseChange L).unique.symm

/-- The representing bijection is a group isomorphism over every
L-algebra, with exactly the original functor's action on that algebra. -/
def basePoints (R : Type) [CommRing R] [Algebra L R] :
    (P.groupScheme.extendField L).Point R ≃* (F.baseChange L).obj R :=
  (P.realizes_baseChange L).equiv R

theorem basePoints_natural {R S : Type} [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    (u : R →ₐ[L] S) (p : (P.groupScheme.extendField L).Point R) :
    P.basePoints L S (Point.extend u p) = (F.baseChange L).map u (P.basePoints L R p) :=
  (P.baseChange L).natural u p.eval

end Coordinates
end GroupFunctor

end
end CharTwo
