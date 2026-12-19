import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.Ideal.Maps

/-!
# Lifting at a regular parameter and order from an augmentation ideal

The first statement uses a one-periodic additive complex over a ring with
a parameter and a map to its special fiber. Surjectivity is required only
on homology classes. The second treats ideals in a decreasing filtration.
No claim about a particular algebraic group is included in these statements.
-/

namespace Frontier.Rees
set_option autoImplicit false

structure Family {S A : Type*} [CommRing S] [CommRing A]
    (t : S) (π : S →+* A) (D : S →+ S) (d : A →+ A) : Prop where
  regular : Function.Injective (fun s : S => t * s)
  onto : Function.Surjective π
  fiber : ∀ b, π b = 0 ↔ ∃ c, b = t * c
  linear : ∀ b, D (t * b) = t * D b
  complex : ∀ b, D (D b) = 0
  reduction : ∀ b, d (π b) = π (D b)
  symbols : ∀ a, d a = 0 → ∃ z b, D z = 0 ∧ a = π z + d b

def familyStatement : Prop :=
  ∀ (S A : Type) [CommRing S] [CommRing A]
    (t : S) (π : S →+* A) (D : S →+ S) (d : A →+ A),
    Family t π D d →
    (∀ a, d a = 0 → ∃ z, D z = 0 ∧ π z = a) ∧
    (∀ (n : ℕ) (a : S), (∃ b, D b = t^n * a) ↔ ∃ c, D c = a) ∧
    (∀ (n : ℕ) (b : S), (∃ a, D b = t^n * a) ↔
        ∃ z u, D z = 0 ∧ b = z + t^n * u) ∧
    (∀ (n : ℕ) (x : S), D x = 0 →
        ((∃ a b, x = D b + t^n * a) ↔ ∃ a b, D a = 0 ∧ x = D b + t^n * a)) ∧
    (∀ x, D x = 0 → ((∃ b, π x = d b) ↔ ∃ a u, D u = 0 ∧ x = D a + t * u))

/-- The strict multiplication condition says that the product of any two
nonzero initial terms is nonzero. The last two hypotheses use a multiplicative
norm, or the class of the square of a cochain. -/
structure Orders {A R : Type*} [CommRing A] [CommRing R]
    (m : Ideal A) (N : A →+* R) (F : ℕ → Ideal R) : Prop where
  zero : F 0 = ⊤
  proper : (1 : R) ∉ F 1
  down : Antitone F
  gap : F 1 = F 2
  mul : ∀ i j, F i * F j ≤ F (i + j)
  strict : ∀ (i j : ℕ) (x y : R), x ∈ F i → x ∉ F (i+1) →
    y ∈ F j → y ∉ F (j+1) → x * y ∉ F (i+j+1)
  aug : ∀ a ∈ m, N a ∈ F 1
  rep : ∀ (i : ℕ) (x : R), x ∈ F i → ∃ a ∈ m^i, N a = x^2

/-- A monic equation of positive degree with coefficient of X^i in I^(n-i).
This is the definition of dependence integral over the ideal I. -/
def overIdeal {R : Type*} [CommRing R] (I : Ideal R) (x : R) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ c : ℕ → R, (∀ i < n, c i ∈ I^(n-i)) ∧
     x^n + ∑ i ∈ Finset.range n, c i * x^i = 0

def orderStatement : Prop :=
  ∀ (A R : Type) [CommRing A] [CommRing R]
    (m : Ideal A) (N : A →+* R) (F : ℕ → Ideal R), Orders m N F →
    (∀ (q : ℕ) (x : R), x ∈ F q ↔ x^2 ∈ (F 1)^q) ∧
    (∀ (q : ℕ) (x : R), overIdeal ((F 1)^q) x ↔ x ∈ F (2*q)) ∧
    (∀ (B S : Type) [CommRing B] [CommRing S]
        (n : Ideal B) (M : B →+* S) (G : ℕ → Ideal S), Orders n M G →
        ∀ f : R →+* S, (∀ x ∈ F 1, f x ∈ G 1) →
          ∀ (q : ℕ) (x : R), x ∈ F q → f x ∈ G q)

end Frontier.Rees

