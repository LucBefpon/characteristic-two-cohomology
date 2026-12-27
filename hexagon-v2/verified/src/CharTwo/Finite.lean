import CharTwo.Evaluation
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Finite generation for the two cohomology algebras

The same quadratic integrality argument works for cycles (pair an element
with itself) and invariants of an involution (pair it with its image).
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false

variable {K Q : Type} [Field K] [CommRing Q] [Algebra K Q]

theorem finite_intermediate {S B : Subalgebra K Q} (h : S ≤ B)
    [Algebra.FiniteType K S] [Module.Finite S Q] :
    RingHom.Finite (Subalgebra.inclusion h).toRingHom := by
  let := Algebra.FiniteType.isNoetherianRing K S
  let := isNoetherian_of_isNoetherianRing_of_finite S Q
  let := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let f : B →ₗ[S] Q := {
    toFun := Subtype.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f Subtype.val_injective

theorem finiteType_intermediate {S B : Subalgebra K Q} (h : S ≤ B)
    [Algebra.FiniteType K S] [Module.Finite S Q] : Algebra.FiniteType K B := by
  let := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower K S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module.Finite S B := finite_intermediate h
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K S)
    (Module.Finite.finiteType B)

open Polynomial in
theorem quadratic_integral (S : Subalgebra K Q) (x y : Q) (h₁ : x + y ∈ S)
    (h₂ : x * y ∈ S) : IsIntegral S x := by
  let a : S := ⟨x + y, h₁⟩
  let b : S := ⟨x * y, h₂⟩
  refine ⟨X ^ 2 - (C a * X - C b), monic_X_pow_sub ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_sub_le _ _)
    exact max_lt (lt_of_le_of_lt (degree_C_mul_X_le _) (by decide))
      (lt_of_le_of_lt degree_C_le (by decide))
  · change aeval x (X ^ 2 - (C a * X - C b)) = 0
    rw [map_sub, map_pow, aeval_X, map_sub, map_mul, aeval_X, aeval_C, aeval_C]
    change x ^ 2 - ((x + y) * x - x * y) = 0
    rw [add_mul, mul_comm y x, add_sub_cancel_right, pow_two, sub_self]

theorem finite_over_generators [Algebra.FiniteType K Q] (S : Subalgebra K Q)
    (t : Set Q) (ht : Algebra.adjoin K t = ⊤) (hi : ∀ x ∈ t, IsIntegral S x) :
    Module.Finite S Q := by
  let : Algebra.FiniteType S Q := Algebra.FiniteType.of_restrictScalars_finiteType K S Q
  have h : Algebra.IsIntegral S Q := by
    constructor
    intro x
    have hx : x ∈ Algebra.adjoin K t := by rw [ht]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hi x hx
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply K S Q]
      exact isIntegral_algebraMap
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
  exact Algebra.IsIntegral.finite

/-- If a subalgebra contains the traces and norms of a choice of pairings
of elements of the ambient affine algebra, it is affine too. -/
theorem finiteType_of_pairs [Algebra.FiniteType K Q] (B : Subalgebra K Q)
    (f : Q → Q) (ha : ∀ x, x + f x ∈ B) (hm : ∀ x, x * f x ∈ B) :
    Algebra.FiniteType K B := by
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := K) (A := Q)
  let s := (fun x => x + f x) '' (t : Set Q) ∪ (fun x => x * f x) '' (t : Set Q)
  let S := Algebra.adjoin K s
  have hs : S ≤ B := by
    apply Algebra.adjoin_le
    rintro y (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩)
    · exact ha x
    · exact hm x
  let : Algebra.FiniteType K S := Algebra.FiniteType.adjoin_of_finite
    ((t.finite_toSet.image _).union (t.finite_toSet.image _))
  let : Module.Finite S Q := finite_over_generators S _ ht fun x hx =>
    quadratic_integral S x (f x) (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩))
      (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  exact finiteType_intermediate hs

namespace Differential
variable (D : Differential K Q) [CharP K 2] [Algebra.FiniteType K Q]

theorem cycles_finiteType : Algebra.FiniteType K D.cycles := by
  refine finiteType_of_pairs D.cycles id ?_ ?_
  · intro x
    rw [id_eq, twice K]
    exact D.cycles.zero_mem
  · intro x
    rw [id_eq, ← pow_two]
    exact D.sq_cycle x

theorem cohomology_finiteType : Algebra.FiniteType K D.H := by
  let := D.cycles_finiteType
  exact Algebra.FiniteType.of_surjective D.cls D.cls_surjective

theorem eval_finite : RingHom.Finite D.eval.toRingHom := by
  let := D.eval.toRingHom.toAlgebra
  let : IsScalarTower K D.H D.Cone := IsScalarTower.of_algebraMap_eq fun c =>
    (D.eval.commutes c).symm
  let : Algebra.FiniteType K D.Cone := Algebra.FiniteType.of_surjective _ D.restrict_surjective
  let : Algebra.FiniteType D.H D.Cone :=
    Algebra.FiniteType.of_restrictScalars_finiteType K D.H D.Cone
  have : Algebra.IsIntegral D.H D.Cone := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := D.square_in_range x
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [← hy]
    exact isIntegral_algebraMap (x := y)
  exact Algebra.IsIntegral.finite
end Differential
end
end CharTwo
