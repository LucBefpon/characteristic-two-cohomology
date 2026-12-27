import PhaseTwo.ManuscriptChowDegree
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Affine cycles and rational equivalence in the cubical presentation
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

variable [Algebra F R] [Algebra F A]

def cut (I : Ideal R) (x : R) := I ⊔ Ideal.span {x}
def residual (I : Ideal R) (x : R) : Ideal R where
  carrier := {y | x * y ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change x * (a + b) ∈ I
    rw [mul_add]
    exact I.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change x * (a * b) ∈ I
    rw [mul_left_comm]
    exact I.mul_mem_left a hb

def delta (t : A) (c : F) : A := t - algebraMap F A c

structure EndAt (r : R →ₐ[F] A) (t : A) (c : F) (I : Ideal R) : Prop where
  regular : ∀ y, delta t c * y = 0 → y = 0
  ker : ∀ x, x ∈ I ↔ delta t c ∣ r x
  onto : ∀ y, ∃ x, delta t c ∣ y - r x

/-- A closed family in Spec R × A¹, with proper intersection with both faces. -/
def Joined (F : Type) [Field F] [Algebra F R] (I J : Ideal R) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra F A) (r : R →ₐ[F] A) (t : A),
    (∀ U : Subalgebra F A, t ∈ U → (∀ x, r x ∈ U) → ∀ y, y ∈ U) ∧
    EndAt r t 0 I ∧ EndAt r t 1 J

/-- Closed subschemes as cycles with multiplicity. The residual relation
is the exact sequence for multiplication by x on R/I. -/
structure Bounds (R : Type) [CommRing R] where
  bound : Ideal R → Prop
  lower : Ideal R → Prop

variable (F) (d : Bounds R)

abbrev Cycles := ({I : Ideal R // d.bound I} →₀ ℤ)

def cycle (I : Ideal R) (hi : d.bound I) : Cycles d := Finsupp.single ⟨I,hi⟩ 1

inductive Rel : Cycles d → Prop where
  | lower (I : Ideal R) (h : d.bound I) (l : d.lower I) : Rel (cycle d I h)
  | split (I : Ideal R) (x : R) (h : d.bound I) (g : d.bound (residual I x))
      (f : d.bound (cut I x)) :
      Rel (cycle d I h - (cycle d (residual I x) g + cycle d (cut I x) f))
  | family (I J : Ideal R) (h : d.bound I) (g : d.bound J) (e : Joined F I J) :
      Rel (cycle d I h - cycle d J g)

def relations := Submodule.span ℤ {z : Cycles d | Rel F d z}

abbrev Chow := Cycles d ⧸ relations F d

def cl (I : Ideal R) (h : d.bound I) : Chow F d :=
  (relations F d).mkQ (cycle d I h)

theorem cl_lower (I : Ideal R) (h : d.bound I) (l : d.lower I) :
    cl F d I h = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Rel.lower _ _ l))

theorem cl_split (I : Ideal R) (x : R) (h : d.bound I) (g : d.bound (residual I x))
    (f : d.bound (cut I x)) :
    cl F d I h = cl F d (residual I x) g + cl F d (cut I x) f := by
  apply sub_eq_zero.mp
  unfold cl
  rw [← map_add,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Rel.split _ _ _ _ _))

theorem cl_family (I J : Ideal R) (h : d.bound I) (g : d.bound J) (e : Joined F I J) :
    cl F d I h = cl F d J g := by
  apply sub_eq_zero.mp
  unfold cl
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Rel.family _ _ _ _ e))

end
end PhaseTwo.ManuscriptChow
