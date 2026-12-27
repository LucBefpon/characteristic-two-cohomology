import PhaseTwo.CoverTwistTransport
import CharTwo.GroupFunctor

/-! # Representability of the scalar conjugate -/

namespace PhaseTwo.CoverTwist
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B C D R S : Type}
    [CommRing A] [Algebra L A] [CommRing B] [Algebra L B]
    [CommRing C] [Algebra L C] [CommRing D] [Algebra L D]
    [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {σ : L ≃ₐ[K] L}
    {X : AffineGroup L A} {Y : AffineGroup L B}
    {Z : AffineGroup L C} {W : AffineGroup L D}


namespace Turn

theorem finite_type (σ : L ≃ₐ[K] L) (B : Type) [CommRing B] [Algebra L B]
    [Algebra.FiniteType L B] : Algebra.FiniteType L (Turn σ B) := by
  rw [← RingHom.finiteType_algebraMap]
  exact (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType L B)).comp
    (RingHom.FiniteType.of_surjective σ.toRingEquiv.toRingHom σ.surjective)

def functor (σ : L ≃ₐ[K] L) (Y : AffineGroup L B) : GroupFunctor L where
  obj R _ _ := Y.Point (Turn σ R)
  group _ _ _ := inferInstance
  map u := Point.extend (map σ u)
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

def chart (σ : L ≃ₐ[K] L) (Y : AffineGroup L B) (R : Type) [CommRing R] [Algebra L R] :
    (Turn σ.symm B →ₐ[L] R) ≃ Y.Point (Turn σ R) where
  toFun f := ⟨(reverse σ B).symm.map (semi σ R).symm f⟩
  invFun x := (reverse σ B).map (semi σ R) x.eval
  left_inv f := (reverse σ B).map_inverse (semi σ R) f
  right_inv x := Point.ext ((reverse σ B).inverse_map (semi σ R) x.eval)

def coordinates (σ : L ≃ₐ[K] L) (Y : AffineGroup L B) :
    (functor σ Y).Coordinates (Turn σ.symm B) where
  chart := chart σ Y
  natural _ _ := rfl

def groupScheme (σ : L ≃ₐ[K] L) (Y : AffineGroup L B) : AffineGroup L (Turn σ.symm B) :=
  (coordinates σ Y).groupScheme

def underlying {v : R ≃+* S} (hv : Semi σ v) : R →ₐ[L] Turn σ S where
  __ := (val σ S).symm.toRingHom.comp v.toRingHom
  commutes' := hv

/-- The change on coordinate rings is the identity on the underlying ring.
All products, including over nonreduced rings, are preserved by the twist. -/
def transport (σ : L ≃ₐ[K] L) (Y : AffineGroup L B) :
    Transport σ Y (groupScheme σ Y) where
  ring := (val σ.symm B).symm
  scalar := reverse σ B
  product := by
    intro R S _ _ _ _ v hv x y
    let a : (groupScheme σ Y).Point S ≃* Y.Point (Turn σ S) := (coordinates σ Y).points S
    apply a.injective
    rw [map_mul]
    exact map_mul (Point.extend (underlying hv)) x y

end Turn


end
end PhaseTwo.CoverTwist
