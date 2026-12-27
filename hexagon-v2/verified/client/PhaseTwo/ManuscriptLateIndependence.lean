import PhaseTwo.ManuscriptLateLeadingProducts

/-! # Proposition 12.1, independence of the paired products on the frame

Take the lowest occurring power of the one-parameter variable in a
putative relation. The coefficient of the monomial of any tableau
at that order detects precisely its scalar.
-/
namespace PhaseTwo.ManuscriptLate.Minors
noncomputable section
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {α β γ ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ι] {R S K : Type} [CommRing R] [CommRing S] [Field K]
open Grass
open CharTwo.ExtensionA204.ConcreteExamples
variable {n r : ℕ}
variable {I H J U V L : Col n}
variable {w v : Word n} {t j : ℕ}

theorem Initial.smul [Algebra K R] {p : Polynomial R} {a : R} {m : ℕ}
    (h : Initial p m a) (c : K) : Initial (c • p) m (c • a) := by
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,Algebra.smul_def]
  simpa only [zero_add] using (Initial.constant (algebraMap K R c)).mul h

open MvPolynomial

theorem independent (K : Type) [Field K] [CharP K 2] (n r : ℕ) :
    LinearIndependent K (productAt (r := r) (witness K n r)) := by
  classical
  rw [linearIndependent_iff]
  intro g hg
  by_contra hn
  obtain ⟨x,hx,hmin⟩ := exists_min_image g.support (fun t => height t.val)
    (Finsupp.support_nonempty_iff.mpr hn)
  let u : Tableau n r → Coordinates n K := fun y =>
    if height y.val = height x.val then g y • monomial (signature y.val) 1 else 0
  have hh (y) (hy : y ∈ g.support) :
      Initial (g y • productAt (witness K n r) y) (height x.val) (u y) := by
    have ht := (tableau_initial K y).smul (g y)
    by_cases he : height y.val = height x.val
    · rw [show u y = _ from ite_eq_left he,← he]
      exact ht
    rw [show u y = 0 from ite_eq_right he]
    exact ht.lower (lt_of_le_of_ne (hmin y hy) (Ne.symm he))
  have hs := Initial.sum hh
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at hg
  rw [hg] at hs
  have he := congrArg (fun p : Coordinates n K => p.coeff (signature x.val)) hs.of_zero
  rw [coeff_sum,sum_eq_single_of_mem x hx] at he
  · have hu : u x = g x • monomial (signature x.val) 1 := ite_eq_left rfl
    rw [hu,coeff_smul,coeff_monomial,ite_eq_left rfl,smul_eq_mul,mul_one] at he
    exact (Finsupp.mem_support_iff.mp hx) (by simpa using he)
  intro y _ hy
  have hne : signature y.val ≠ signature x.val := fun h => hy (signature_injective h)
  unfold u
  split
  · simp [coeff_monomial,hne]
  simp

end
end PhaseTwo.ManuscriptLate.Minors
