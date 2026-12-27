import CharTwo.RationalUntwist

/-!
# The inverse scalar change on arbitrary commutative test algebras

Points of the twist over R are naturally points of G over R with
scalars acting by their squares. The same convention on the target
algebra gives all its points after this change when K is perfect.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct AffineGroup Relative
variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}


namespace Untwist

def forward (p : B →ₐ[K] R) : Untwist K B →ₐ[K] Untwist K R where
  __ := (of K R).toRingHom.comp (p.toRingHom.comp (of K B).symm.toRingHom)
  commutes' c := congrArg (of K R) (p.commutes (c^2))

theorem forward_apply (p : B →ₐ[K] R) (x : Untwist K B) :
    forward p x = of K R (p x.val) := rfl

def backward [IsAlgClosed K] (p : Untwist K B →ₐ[K] Untwist K R) : B →ₐ[K] R where
  __ := (of K R).symm.toRingHom.comp (p.toRingHom.comp (of K B).toRingHom)
  commutes' c := by
    obtain ⟨k,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : (0:ℕ) < 2)
    exact congrArg val (p.commutes k)

def pointEquiv [IsAlgClosed K] (B R : Type) [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] : (B →ₐ[K] R) ≃ (Untwist K B →ₐ[K] Untwist K R) where
  toFun := forward
  invFun := backward
  left_inv _ := AlgHom.ext fun _ => rfl
  right_inv _ := AlgHom.ext fun _ => rfl

theorem pointEquiv_forward [IsAlgClosed K] (p : B →ₐ[K] R) :
    pointEquiv (K := K) B R p = forward p := rfl

end Untwist

namespace AffineGroup
variable (G) (R : Type) [CommRing R] [Algebra K R]

def untwistPoint : G.frobeniusTwist.Point R ≃* G.Point (Untwist K R) :=
  G.restrictPoint (Scalars K) (Target K R)

variable {R}

theorem untwistPoint_eval (g : G.frobeniusTwist.Point R) (a : A) :
    (G.untwistPoint R g).eval a = Untwist.of K R (g.eval (gen K A a)) := rfl

theorem untwistPoint_natural (g : G.frobeniusTwist.Point R) (p : R →ₐ[K] S) :
    G.untwistPoint S (Point.extend p g) = Point.extend (Untwist.forward p) (G.untwistPoint R g) := rfl

theorem untwistPoint_frobenius (g : G.Point R) (a : A) :
    (G.untwistPoint R (G.relativeFrobenius.point g)).eval a = Untwist.of K R (g.eval a ^ 2) := by
  rw [G.untwistPoint_eval,Hom.point_eval,G.relativeFrobenius_gen,map_pow]

end AffineGroup
end
end CharTwo

