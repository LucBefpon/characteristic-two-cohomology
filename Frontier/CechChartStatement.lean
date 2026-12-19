import Frontier.CechStatement
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! # Čech coordinates for a polynomial algebra in characteristic two

A monomial of exponent e on the localization at the variables in s
exists precisely when the negative exponents are supported on s.
All inputs at any bidegree have finite monomial support.
-/

namespace Frontier.Cech
set_option autoImplicit false

abbrev Coeff (K ι : Type) := (ι → ℤ) → Finset ι → K

variable {K ι : Type} [CommRing K] [DecidableEq ι]

def up (f : Finset ι → K) (s : Finset ι) : K :=
  ∑ i ∈ s, f (s.erase i)

def horizontal (K ι : Type) [CommRing K] [DecidableEq ι] :
    Coeff K ι →+ Coeff K ι :=
  AddMonoidHom.mk' (fun f e => up (f e)) (by
    intro f g
    funext e s
    simp only [Pi.add_apply, up, Finset.sum_add_distrib])

def laurent (K ι : Type) [CommRing K] [Fintype ι]
    (p : ℕ) (n : ℤ) (f : Coeff K ι) : Prop :=
  (∃ T : Finset (ι → ℤ), ∀ e s, f e s ≠ 0 → e ∈ T) ∧
   ∀ e s, f e s ≠ 0 →
     s.card = p ∧ (∑ j, e j) + p = n ∧ (∀ j, e j < 0 → j ∈ s)

def chartStatement : Prop :=
  ∀ (K ι : Type) [CommRing K] [CharP K 2] [Fintype ι] [DecidableEq ι]
    (v : Coeff K ι →+ Coeff K ι),
    (∀ p n f, laurent K ι p n f → laurent K ι p (n+1) (v f)) →
    (∀ f, v (v f) = 0) →
    (∀ f, v (horizontal K ι f) = horizontal K ι (v f)) →
    Grid (Fintype.card ι) (laurent K ι) (horizontal K ι) v ∧
    (upper (laurent K ι) (horizontal K ι) v →
     ∀ n : ℤ, 0 < n →
       first (laurent K ι) (horizontal K ι) v n ∧
       column (laurent K ι) (horizontal K ι) v 0 n)

end Frontier.Cech
