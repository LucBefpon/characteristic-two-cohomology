import Frontier.LiftStatement

/-!
# A filtered two-term differential and the comparison rings

H n consists of homogeneous representatives of order n. The maps d₀ and d₁
preserve and raise order respectively. The final condition on D is a
strictness condition on the image filtration, as supplied by Artin--Rees.
-/
namespace Frontier.Lift
set_option autoImplicit false

variable {P : Type} [AddCommGroup P]

structure Orders (P : Type) [AddCommGroup P] where
  F : ℕ → AddSubgroup P
  H : ℕ → AddSubgroup P
  d₀ : P →+ P
  d₁ : P →+ P

namespace Orders
variable (X : Orders P)
def D : P →+ P := X.d₀ + X.d₁

structure Good : Prop where
  dec : Antitone X.F
  inside (n : ℕ) : X.H n ≤ X.F n
  unique {n : ℕ} {x : P} : x ∈ X.H n → x ∈ X.F (n+1) → x = 0
  symbol {n : ℕ} {x : P} : x ∈ X.F n → ∃ y ∈ X.H n, x - y ∈ X.F (n+1)
  first (n : ℕ) {x : P} : x ∈ X.H n → X.d₀ x ∈ X.H n
  second (n : ℕ) {x : P} : x ∈ X.H n → X.d₁ x ∈ X.H (n+1)
  stable (n : ℕ) {x : P} : x ∈ X.F n → X.D x ∈ X.F n
  square (p : P) : X.D (X.D p) = 0
  deep (n : ℕ) : ∃ m, ∀ p, X.D p ∈ X.F m → ∃ t ∈ X.F n, X.D t = X.D p

/-- Homogeneous representative of an element on the second page. -/
def Cycle (n : ℕ) (x : P) : Prop :=
  x ∈ X.H n ∧ X.d₀ x = 0 ∧ ∃ y ∈ X.H (n+1), X.d₁ x = X.d₀ y

/-- A representative of zero on the second page. The term of degree
minus one is required to vanish when n is zero. -/
def Early (n : ℕ) (x : P) : Prop :=
  ∃ c ∈ X.H n, ∃ e ∈ X.H (n-1), (n = 0 → e = 0) ∧ X.d₀ e = 0 ∧
    x = X.d₀ c + X.d₁ e

/-- The coefficient x lifts to an actual cycle. -/
def Actual (n : ℕ) (x : P) : Prop :=
  x ∈ X.H n ∧ ∃ t ∈ X.F (n+1), X.D (x+t) = 0

/-- The coefficient x is the symbol of a boundary of arbitrary origin. -/
def Hit (n : ℕ) (x : P) : Prop :=
  x ∈ X.H n ∧ ∃ p, X.D p - x ∈ X.F (n+1)

end Orders

/-- Quotient maps out of the symbols R of actual cycles. The first map
uses the early classes in A. The second takes the actual class in C. -/
structure Presentation (P R A C : Type) [AddCommGroup P] [CommRing R]
    [CommRing A] [CommRing C] where
  X : Orders P
  u : R →+* A
  v : R →+* C
  mark : ℕ → P → R
  label : ℕ → P → A

namespace Presentation
variable {R A C : Type} [CommRing R] [CommRing A] [CommRing C]
    (Y : Presentation P R A C)

/-- Grading hypotheses are given as additive generation conditions, so
the conclusion is independent of a concrete direct-sum implementation.
They do not assume that all early classes lift, or that the kernels agree. -/
structure Compatible : Prop where
  good : Y.X.Good
  onto : Function.Surjective Y.v
  squares (a : A) : ∃ r, Y.u r = a ^ 2
  represents {n x} : Y.X.Actual n x → Y.u (Y.mark n x) = Y.label n x
  earlyZero {n x} : Y.X.Cycle n x → (Y.label n x = 0 ↔ Y.X.Early n x)
  actualZero {n x} : Y.X.Hit n x → Y.v (Y.mark n x) = 0
  graded (S : AddSubgroup R) :
    (∀ n x, Y.X.Actual n x → Y.u (Y.mark n x) = 0 → Y.mark n x ∈ S) →
    ∀ r, Y.u r = 0 → r ∈ S
  spanning (S : AddSubgroup A) :
    (∀ n x, Y.X.Cycle n x → Y.label n x ∈ S) → ∀ a, a ∈ S

end Presentation

def recoveryStatement : Prop :=
  ∀ (P R A C : Type) [AddCommGroup P] [CommRing R] [CommRing A] [CommRing C]
    [IsDomain A] [CharP A 2] (Y : Presentation P R A C) (d : ℕ),
    Y.Compatible →
    ringKrullDim A < ↑(d+1) → (↑d ≤ ringKrullDim C) →
    (∀ n x, Y.X.Cycle n x ↔ Y.X.Actual n x) ∧
    (∀ n x, Y.X.Hit n x ↔ x ∈ Y.X.H n ∧ Y.X.Early n x) ∧
    (∃ e : C ≃+* A, ∀ r, e (Y.v r) = Y.u r) ∧ IsDomain C

end Frontier.Lift
