import CharTwo.FamilyImages
import CharTwo.FamilyReduction
import CharTwo.FamilyPeriodic

/-!
# Invariant Laurent polynomials and Tate classes

The cycles are exactly the polynomials with fixed coefficients. Each
coefficient must satisfy its own order bound. Passing to Tate classes
coefficient by coefficient gives a surjection onto the Rees algebra of F.
-/
namespace CharTwo.Family
noncomputable section
open Symbol Frontier.Tate
set_option autoImplicit false
set_option maxHeartbeats 700000
variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
  (s : A →+* A) [Fixes K s] (m : Ideal A)


def fixedOrder (s : A →+* A) (m : Ideal A) (q : ℕ) : Ideal (fixedRing s) :=
  (m ^ q).comap (fixedRing s).subtype

instance : Filtration (fixedOrder s m) where
  zero := by
    apply top_unique
    intro x _
    exact mem_zero (adic m) x.val
  down := by
    intro i j he x hx
    exact Ideal.pow_le_pow_right he (show x.val ∈ m ^ j from hx)
  mul i j := by
    apply Ideal.mul_le.mpr
    intro x hx y hy
    exact mul_pow_mem (show x.val ∈ m ^ i from hx) (show y.val ∈ m ^ j from hy)

def forget : fixedRing s →ₐ[K] A := ⟨(fixedRing s).subtype,fun _ => rfl⟩

theorem preserve_fixed : (filtration K (fixedOrder s m)).Preserves (filtration K (adic m)) (forget K s) :=
  fun _ _ hx => hx

theorem preserve_class : (filtration K (fixedOrder s m)).Preserves (filtration K (F s m)) (clsAlg K s) :=
  fun _ a ha => ⟨a,ha,rfl⟩

def classes : Rees K (fixedOrder s m) →ₐ[Polynomial K] Rees K (F s m) :=
  (preserve_class K s m).paramMap

theorem classes_coeff (x : Rees K (fixedOrder s m)) (i : ℤ) :
    (classes K s m x).val.coeff i = cls s (x.val.coeff i) :=
  (preserve_class K s m).param_coeff x i

theorem classes_onto : Function.Surjective (classes K s m) :=
  (preserve_class K s m).param_onto fun _ _ hx => hx

end
end CharTwo.Family
namespace CharTwo.Symbol.Tangent
noncomputable section
open Family
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type) {A : Type} [Field K] [CommRing A] [Algebra K A]
  {s : A →+* A} [Fixes K s] {m : Ideal A} (h : Tangent s m)

open Frontier.Tate
variable [CharP A 2]

def periodic : Periodic (Polynomial K) (Rees K (adic m)) Polynomial.X where
  d := h.operator K
  sq := h.operator_sq K
  one := h.operator_one K
  product x y := by
    rw [Increasing.scalar_polynomial,Polynomial.aeval_X]
    exact h.operator_product K x y

theorem cycle_iff (x : Rees K (adic m)) :
    x ∈ (h.periodic K).cycles ↔ ∀ i : ℤ, s (x.val.coeff i) = x.val.coeff i := by
  change h.operator K x = 0 ↔ _
  rw [h.operator_zero_iff K]
  constructor
  · intro e i
    rw [← h.involution_coeff K x i,e]
  · intro he
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    ext i
    exact (h.involution_coeff K x i).trans (he i)

def toCycles : Rees K (fixedOrder s m) →ₐ[Polynomial K] (h.periodic K).cycles :=
  (preserve_fixed K s m).paramMap.codRestrict _ (fun x => (h.cycle_iff K _).mpr fun i => by
    rw [(preserve_fixed K s m).param_coeff]
    exact fixedRing_eq _)

theorem toCycles_coeff (x : Rees K (fixedOrder s m)) (i : ℤ) :
    (h.toCycles K x).val.val.coeff i = (x.val.coeff i).val :=
  (preserve_fixed K s m).param_coeff x i

theorem toCycles_bijective : Function.Bijective (h.toCycles K) := by
  constructor
  · intro x y e
    exact (preserve_fixed K s m).param_injective Subtype.val_injective (congrArg Subtype.val e)
  · intro z
    have hz := (h.cycle_iff K z.val).mp z.prop
    have he := ((preserve_fixed K s m).param_image z.val).mpr
      (fun i => ⟨⟨z.val.val.coeff i,hz i⟩,z.val.prop i,rfl⟩)
    obtain ⟨a,ha⟩ := he
    exact ⟨a,Subtype.ext ha⟩

def fixedCycles : Rees K (fixedOrder s m) ≃ₐ[Polynomial K] (h.periodic K).cycles :=
  AlgEquiv.ofBijective (h.toCycles K) (h.toCycles_bijective K)

end
end CharTwo.Symbol.Tangent
