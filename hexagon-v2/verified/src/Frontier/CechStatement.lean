import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Basic

/-!
# A bounded double complex in total degrees

The first index is the horizontal column. The second index is total degree,
allowed to be negative in Laurent charts. Gradings are predicates on a
common ambient abelian group, as for arrays of monomial coefficients.
-/
namespace Frontier.Cech
set_option autoImplicit false

variable {A : Type} [AddCommGroup A]

structure Grid (width : ℕ) (grade : ℕ → ℤ → A → Prop)
    (h v : A →+ A) : Prop where
  zero (p n) : grade p n 0
  sub {p n x y} : grade p n x → grade p n y → grade p n (x-y)
  stop {p n x} : grade p n x → width < p → x = 0
  horizontal {p n x} : grade p n x → grade (p+1) (n+1) (h x)
  vertical {p n x} : grade p n x → grade p (n+1) (v x)
  hsquare (x) : h (h x) = 0
  vsquare (x) : v (v x) = 0
  commute (x) : v (h x) = h (v x)
  start {n x} : 0 < n → grade 0 n x → h x = 0 → x = 0
  exact {p n x} : 0 < n → grade (p+1) n x → h x = 0 →
    ∃ y, grade p (n-1) y ∧ x = h y

/-- Exactness on vertical cohomology at a positive column. -/
def column (grade : ℕ → ℤ → A → Prop) (h v : A →+ A)
    (p : ℕ) (n : ℤ) : Prop :=
  ∀ x, grade (p+1) n x → v x = 0 →
    (∃ y, grade (p+2) n y ∧ h x = v y) →
      ∃ z w, grade p (n-1) z ∧ v z = 0 ∧
        grade (p+1) (n-1) w ∧ x = h z + v w

def first (grade : ℕ → ℤ → A → Prop) (h v : A →+ A) (n : ℤ) : Prop :=
  ∀ x, grade 0 n x → v x = 0 →
    (∃ y, grade 1 n y ∧ h x = v y) →
      ∃ w, grade 0 (n-1) w ∧ x = v w

def upper (grade : ℕ → ℤ → A → Prop) (h v : A →+ A) : Prop :=
  ∀ (p : ℕ) (n : ℤ), 0 < n → column grade h v (p+1) n

def exclusionStatement : Prop :=
  ∀ (A : Type) [AddCommGroup A] (width : ℕ)
    (grade : ℕ → ℤ → A → Prop) (h v : A →+ A),
    Grid width grade h v → upper grade h v →
    ∀ n : ℤ, 0 < n → first grade h v n ∧ column grade h v 0 n

end Frontier.Cech
