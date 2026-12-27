import PhaseTwo.LineRingFinite

/-!
# Adjoining finitely many square roots without introducing nilpotents

Use the original ring with scalars restricted along Frobenius. The resulting
subalgebra exists over imperfect fields and for arbitrary coefficient rings.
-/
namespace PhaseTwo.RootExtension
noncomputable section
open CharTwo CharTwo.AffineGroup
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K R S T : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

def square (K R : Type) [Field K] [CharP K 2] [CommRing R] [Algebra K R] :
    R →ₐ[K] Untwist K R where
  toFun a := Untwist.of K R (a^2)
  map_zero' := by rw [zero_pow (by decide : 2 ≠ 0),map_zero]
  map_one' := by rw [one_pow,map_one]
  map_add' a b := by rw [AffineGroup.add_sq K,map_add]
  map_mul' a b := by rw [mul_pow,map_mul]
  commutes' c := by rw [Untwist.algebraMap_eq,map_pow (algebraMap K R)]

theorem square_apply (a : R) : square K R a = Untwist.of K R (a^2) := rfl

theorem scalar_tower (K R : Type) [Field K] [CharP K 2] [CommRing R] [Algebra K R] :
    letI := (square K R).toAlgebra
    IsScalarTower K R (Untwist K R) := by
  let := (square K R).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun c => ((square K R).commutes c).symm

def adjoin (K : Type) [Field K] [CharP K 2] [Algebra K R] (s : Set R) :
    Subalgebra K (Untwist K R) :=
  letI := (square K R).toAlgebra
  letI := scalar_tower K R
  (Algebra.adjoin R (Untwist.of K R '' s)).restrictScalars K

theorem square_mem (K : Type) [Field K] [CharP K 2] [Algebra K R] (s : Set R) (x : R) :
    square K R x ∈ adjoin K s := by
  let := (square K R).toAlgebra
  exact (Algebra.adjoin R (Untwist.of K R '' s)).algebraMap_mem x

theorem generator_mem (K : Type) [Field K] [CharP K 2] [Algebra K R] {s : Set R} {a : R}
    (ha : a ∈ s) : Untwist.of K R a ∈ adjoin K s := by
  let := (square K R).toAlgebra
  exact Algebra.subset_adjoin (R := R) (Set.mem_image_of_mem (Untwist.of K R) ha)

def inclusion (K : Type) [Field K] [CharP K 2] [Algebra K R] (s : Set R) :
    R →ₐ[K] adjoin K s :=
  (square K R).codRestrict _ (square_mem K s)

variable (K) (s : Set R)

theorem inclusion_injective [IsReduced R] : Function.Injective (inclusion K s) := by
  intro x y h
  exact sq_injective K ((Untwist.of K R).injective (congrArg Subtype.val h))

def original : adjoin K s →+* R :=
  (Untwist.of K R).symm.toRingHom.comp (adjoin K s).val.toRingHom

theorem original_injective : Function.Injective (original K s) :=
  (Untwist.of K R).symm.injective.comp Subtype.val_injective

theorem reduced [IsReduced R] : IsReduced (adjoin K s) :=
  isReduced_of_injective (original K s) (original_injective K s)

theorem domain [IsDomain R] : IsDomain (adjoin K s) :=
  Function.Injective.isDomain (original K s) (original_injective K s)

theorem original_inclusion (x : R) : original K s (inclusion K s x) = x^2 := rfl

theorem exponent (x : adjoin K s) : inclusion K s (original K s x) = x^2 := rfl

theorem finite (hs : s.Finite) : (inclusion K s).Finite := by
  let := (square K R).toAlgebra
  have hi (x : Untwist K R) : IsIntegral R x := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    exact isIntegral_algebraMap (R := R) (A := Untwist K R) (x := Untwist.val x)
  exact Algebra.finite_adjoin_of_finite_of_isIntegral (hs.image (Untwist.of K R)) fun x _ => hi x

end
end PhaseTwo.RootExtension
