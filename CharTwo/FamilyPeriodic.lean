import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Submodule.Ker

/-!
# A one-periodic complex with a deformed product rule

Its homology is the quotient of the subalgebra of cycles by the ideal
of actual images. We work over the full parameter ring and do not
assume exactness of an upcoming scalar extension.
-/
namespace CharTwo.Family
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {B : Type*} {P : Type*} [CommRing B] [CommRing P] [Algebra B P]


structure Periodic (B : Type*) (P : Type*) [CommRing B] [CommRing P] [Algebra B P] (u : B) where
  d : P →ₗ[B] P
  sq : ∀ x, d (d x) = 0
  one : d 1 = 0
  product : ∀ x y, d (x*y) = x*d y + y*d x + algebraMap B P u * d x * d y


namespace Periodic
variable {u : B} (D : Periodic B P u)


theorem d_algebraMap (b : B) : D.d (algebraMap B P b) = 0 := by
  have he : algebraMap B P b = b • (1 : P) := by rw [Algebra.smul_def,mul_one]
  rw [he,map_smul,D.one,smul_zero]

/-- The algebra of cycles. -/
def cycles : Subalgebra B P where
  carrier := {x | D.d x = 0}
  add_mem' := by
    intro x y hx hy
    exact (map_add D.d x y).trans (by rw [show D.d x = 0 from hx, show D.d y = 0 from hy, add_zero])
  mul_mem' := by
    intro x y hx hy
    change D.d (x * y) = 0
    rw [D.product, show D.d x = 0 from hx, show D.d y = 0 from hy]
    simp only [mul_zero,add_zero]
  algebraMap_mem' := D.d_algebraMap
  zero_mem' := map_zero D.d
  one_mem' := D.one

@[simp] theorem mem_cycles (x : P) : x ∈ D.cycles ↔ D.d x = 0 := Iff.rfl

@[simp] theorem d_cycle (z : D.cycles) : D.d z.val = 0 := z.property

/-- Boundaries form an ideal in the algebra of cycles. -/
def boundaries : Ideal D.cycles where
  carrier := {x | ∃ y, D.d y = x.val}
  zero_mem' := ⟨0, map_zero D.d⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, (map_add D.d a b).trans (congrArg₂ (· + ·) ha hb)⟩
  smul_mem' := by
    rintro z x ⟨a, ha⟩
    refine ⟨z.val * a, ?_⟩
    rw [D.product, D.d_cycle, mul_zero, add_zero, mul_zero, zero_mul, add_zero, ha]
    rfl

/-- Total cohomology algebra. -/
abbrev H := ↥D.cycles ⧸ D.boundaries

/-- The quotient map on cycles. -/
def cls : D.cycles →ₐ[B] D.H := Ideal.Quotient.mkₐ B D.boundaries

theorem onto : Function.Surjective D.cls :=
  Ideal.Quotient.mkₐ_surjective B D.boundaries

theorem zero_iff {z : D.cycles} :
    D.cls z = 0 ↔ ∃ x, D.d x = z.val :=
  Ideal.Quotient.eq_zero_iff_mem

theorem eq_iff {z w : D.cycles} :
    D.cls z = D.cls w ↔ ∃ x, D.d x = z.val - w.val :=
  Ideal.Quotient.eq

@[simp] theorem boundary (x : P) : D.cls ⟨D.d x, D.sq x⟩ = 0 :=
  D.zero_iff.mpr ⟨x, rfl⟩

/-- A map on cycles that kills boundaries gives an algebra map on homology. -/
def descend {R : Type*} [CommRing R] [Algebra B R] (f : D.cycles →ₐ[B] R)
    (hf : ∀ a, f ⟨D.d a,D.sq a⟩ = 0) : D.H →ₐ[B] R :=
  Ideal.Quotient.liftₐ D.boundaries f (by
    rintro z ⟨a,ha⟩
    rw [← show (⟨D.d a,D.sq a⟩ : D.cycles) = z from Subtype.ext ha]
    exact hf a)

theorem descend_cls {R : Type*} [CommRing R] [Algebra B R] (f : D.cycles →ₐ[B] R)
    (hf : ∀ a, f ⟨D.d a,D.sq a⟩ = 0) (z : D.cycles) :
    D.descend f hf (D.cls z) = f z := rfl

end Periodic
end
end CharTwo.Family
