import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Locally finite sums in one formal variable

The coefficient ring is arbitrary. The definition requires a proof that
only finitely many summands occur at each exponent. Each summand is
formed by multiplying an actual constant series by a power of the
indeterminate.
-/
namespace CharTwo.Formal
noncomputable section
set_option autoImplicit false
open MvPowerSeries

abbrev Series (R : Type) := MvPowerSeries Unit R

variable {R I : Type} [CommSemiring R]

def LocallyFinite (d : I → ℕ) : Prop :=
  ∀ q : ℕ, {i | d i = q}.Finite

theorem locallyFinite_id : LocallyFinite (id : ℕ → ℕ) :=
  fun q => Set.finite_singleton q

def sum (a : I → R) (d : I → ℕ) (_ : LocallyFinite d) : Series R :=
  fun n => ∑ᶠ i : I, coeff n (C (a i) * X () ^ d i)

theorem term (a : R) (q n : ℕ) :
    coeff (Finsupp.single () q) (C a * X () ^ n) = if n = q then a else 0 := by
  rw [X_pow_eq,←monomial_zero_eq_C,monomial_mul_monomial,zero_add,mul_one,coeff_monomial]
  have h : (Finsupp.single () q = Finsupp.single () n) ↔ n = q := by
    constructor
    · intro he
      simpa only [Finsupp.single_eq_same] using (DFunLike.congr_fun he ()).symm
    · rintro rfl
      rfl
  simp only [h]

theorem coefficient (a : I → R) (d : I → ℕ) (h : LocallyFinite d) (q : ℕ)
    (s : Finset I) (hs : ∀ i, i ∈ s ↔ d i = q) :
    coeff (Finsupp.single () q) (sum a d h) = ∑ i ∈ s, a i := by
  rw [coeff_apply,sum]
  refine (finsum_eq_sum_of_support_subset _ (s := s) ?_).trans ?_
  · intro i hi
    apply (hs i).mpr
    by_contra hn
    apply hi
    dsimp only
    rw [term,ite_eq_right hn]
  exact Finset.sum_congr rfl fun i hi => (term _ _ _).trans (ite_eq_left ((hs i).mp hi))

theorem coefficient_id (a : ℕ → R) (q : ℕ) :
    coeff (Finsupp.single () q) (sum a id locallyFinite_id) = a q := by
  rw [coefficient a id locallyFinite_id q {q} (fun _ => Finset.mem_singleton),Finset.sum_singleton]

theorem ext {x y : Series R}
    (h : ∀ q : ℕ, coeff (Finsupp.single () q) x = coeff (Finsupp.single () q) y) : x = y := by
  apply MvPowerSeries.ext
  intro n
  have e : Finsupp.single () (n ()) = n := by
    apply Finsupp.ext
    intro u
    cases u
    exact Finsupp.single_eq_same
  exact e ▸ h (n ())

end
end CharTwo.Formal

