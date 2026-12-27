import PhaseTwo.HeightFunctor
import PhaseTwo.FrobeniusActionHalf
import CharTwo.UntwistCoaction
import CharTwo.SymbolIndexWeights

/-! # Height on the relative Frobenius twist

In the geometric comparison the change from the inverse scalar twist back to
the original ring is extension of scalars along the Frobenius of the field.
The induced algebra and coaction maps keep the two scalar structures separate.
-/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {X : G.AlgebraAction R}

open Relative

theorem scalar_of_surjective {L S : Type} [Field L] [Algebra K L]
    [CommRing S] [Algebra L S] {e : R →+* S} (hb : Function.Bijective e)
    (hp : ∀ c, e (algebraMap K R c) = algebraMap L S (algebraMap K L c))
    (hs : Function.Surjective (algebraMap K L)) : Scalar.Extends K L e := by
  let : Algebra K S := Algebra.compHom S (algebraMap K L)
  let : IsScalarTower K L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : R →ₐ[K] S := ⟨e,hp⟩
  have h (x : L ⊗[K] R) : ∃ r : R, x = (1 : L) ⊗ₜ[K] r := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,(TensorProduct.tmul_add _ _ _).symm⟩
    | tmul c r =>
      obtain ⟨b,rfl⟩ := hs c
      exact ⟨b • r, by rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one]⟩
  have hi : Function.Bijective (Scalar.extend L f) := by
    constructor
    · intro x y hxy
      obtain ⟨a,rfl⟩ := h x
      obtain ⟨b,rfl⟩ := h y
      rw [Scalar.extend_one,Scalar.extend_one] at hxy
      exact congrArg (fun r => (1 : L) ⊗ₜ[K] r) (hb.injective hxy)
    intro y
    obtain ⟨a,rfl⟩ := hb.surjective y
    exact ⟨(1 : L) ⊗ₜ[K] a,Scalar.extend_one L f a⟩
  exact ⟨AlgEquiv.ofBijective _ hi,Scalar.extend_one L f⟩

variable [CharP K 2]

scoped instance twist_finite [Algebra.FiniteType K A] : Algebra.FiniteType K (Twist K A) :=
  inferInstanceAs (Algebra.FiniteType (Scalars K) (Scalars K ⊗[K] A))

theorem twist_red [Algebra.FiniteType K A] (red : G.Reductive) :
    G.frobeniusTwist.Reductive := red.extendField (Scalars K)

def dropTwist (K R : Type) [CommRing R] : Untwist K R →+* Target K R :=
  (Untwist.of K R).symm.toRingHom

theorem drop_extends (K R : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing R] [Algebra K R] :
    Scalar.Extends K (Scalars K) (dropTwist K R) := by
  refine scalar_of_surjective (Untwist.of K R).symm.bijective (fun _ => rfl) ?_
  intro c
  exact IsAlgClosed.exists_pow_nat_eq (show K from c) (by decide : 0 < 2)

end
end PhaseTwo.HeightField
