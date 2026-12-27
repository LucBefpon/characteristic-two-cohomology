import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations

/-!
# Commutative differential algebras and their cohomology

In characteristic two no Koszul signs are needed. Multiplication on cohomology
is induced by multiplication of cycles. The relationship with the cup product
requires a multiplicative comparison with the bar construction.
-/
namespace CharTwo
set_option autoImplicit false
noncomputable section

/-- A commutative algebra with a square-zero linear derivation.
The grading, if present, is additional data. -/
structure Differential (K Q : Type) [Field K] [CommRing Q] [Algebra K Q] where
  d : Derivation K Q Q
  sq : ∀ x, d (d x) = 0

namespace Differential
variable {K Q : Type} [Field K] [CommRing Q] [Algebra K Q] (D : Differential K Q)

theorem product (x y : Q) : D.d (x * y) = x * D.d y + y * D.d x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The algebra of cycles. -/
def cycles : Subalgebra K Q where
  carrier := {x | D.d x = 0}
  add_mem' := by
    intro x y hx hy
    exact (map_add D.d x y).trans (by rw [show D.d x = 0 from hx, show D.d y = 0 from hy, add_zero])
  mul_mem' := by
    intro x y hx hy
    change D.d (x * y) = 0
    rw [D.product, show D.d x = 0 from hx, show D.d y = 0 from hy, mul_zero, mul_zero, add_zero]
  algebraMap_mem' := D.d.map_algebraMap
  zero_mem' := map_zero D.d
  one_mem' := D.d.map_one_eq_zero

@[simp] theorem mem_cycles (x : Q) : x ∈ D.cycles ↔ D.d x = 0 := Iff.rfl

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
    rw [D.product, D.d_cycle, mul_zero, add_zero, ha]
    rfl

/-- Total cohomology algebra. -/
abbrev H := ↥D.cycles ⧸ D.boundaries

/-- The quotient map on cycles. -/
def cls : D.cycles →ₐ[K] D.H := Ideal.Quotient.mkₐ K D.boundaries

theorem cls_surjective : Function.Surjective D.cls :=
  Ideal.Quotient.mkₐ_surjective K D.boundaries

theorem cls_eq_zero_iff {z : D.cycles} :
    D.cls z = 0 ↔ ∃ x, D.d x = z.val :=
  Ideal.Quotient.eq_zero_iff_mem

theorem cls_eq_iff {z w : D.cycles} :
    D.cls z = D.cls w ↔ ∃ x, D.d x = z.val - w.val :=
  Ideal.Quotient.eq

@[simp] theorem exact_zero (x : Q) : D.cls ⟨D.d x, D.sq x⟩ = 0 :=
  D.cls_eq_zero_iff.mpr ⟨x, rfl⟩

section
variable {B : Type} [CommRing B] [Algebra K B]

/-- A homomorphism out of the cochain algebra that kills the differential
descends to a homomorphism on cohomology. -/
def descend (f : Q →ₐ[K] B) (h : ∀ x, f (D.d x) = 0) : D.H →ₐ[K] B :=
  Ideal.Quotient.liftₐ D.boundaries (f.comp D.cycles.val) <| by
    rintro z ⟨x, hx⟩
    change f z.val = 0
    rw [← hx, h]

@[simp] theorem descend_cls (f : Q →ₐ[K] B) (h : ∀ x, f (D.d x) = 0) (z : D.cycles) :
    D.descend f h (D.cls z) = f z.val := rfl

variable (E : Differential K B)

/-- Functoriality for multiplicative chain maps. -/
def mapCycles (f : Q →ₐ[K] B) (h : ∀ x, E.d (f x) = f (D.d x)) :
    D.cycles →ₐ[K] E.cycles :=
  (f.comp D.cycles.val).codRestrict E.cycles <| by
    intro z
    change E.d (f z.val) = 0
    rw [h, D.d_cycle, map_zero]

def map (f : Q →ₐ[K] B) (h : ∀ x, E.d (f x) = f (D.d x)) : D.H →ₐ[K] E.H :=
  Ideal.Quotient.liftₐ D.boundaries (E.cls.comp (D.mapCycles E f h)) <| by
    rintro z ⟨x, hx⟩
    apply E.cls_eq_zero_iff.mpr
    exact ⟨f x, (h x).trans (congrArg f hx)⟩

@[simp] theorem map_cls (f : Q →ₐ[K] B) (h : ∀ x, E.d (f x) = f (D.d x)) (z : D.cycles) :
    D.map E f h (D.cls z) = E.cls (D.mapCycles E f h z) := rfl

end

/-- Homogeneous classes are the images of homogeneous cycles. -/
def piece (P : Submodule K Q) : Submodule K D.H :=
  (P.comap D.cycles.val.toLinearMap).map D.cls.toLinearMap

theorem mem_piece {P : Submodule K Q} {x : D.H} :
    x ∈ D.piece P ↔ ∃ z : D.cycles, z.val ∈ P ∧ D.cls z = x := Iff.rfl

end Differential
end
end CharTwo
