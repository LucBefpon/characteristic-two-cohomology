import PhaseTwo.ManuscriptLateRootBound

/-! # Proposition 12.1, the initial coefficient at a bounded order -/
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
variable {d m : ℕ} {g : Tableau n r →₀ K}

theorem Initial.before {p : Polynomial R} {z : R} (h : Initial p m z)
    (j : ℕ) (hj : j < m) : p.coeff j = 0 := Pf.init_coeff (h.lower hj)

theorem Initial.next {p : Polynomial R} (h : Initial p m 0) (j : ℕ) (hj : j < m+1) :
    p.coeff j = 0 := by
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hl
  · exact Pf.init_coeff h
  exact h.before _ hl

open MvPolynomial

def atOrder (g : Tableau n r →₀ K) (m : ℕ) (x : Tableau n r) : Coordinates n K :=
  if height x.val = m then g x • monomial (signature x.val) 1 else 0

theorem atOrder_coeff {x : Tableau n r} (hx : x ∈ g.support) (h : height x.val = m) :
    (∑ t ∈ g.support, atOrder g m t).coeff (signature x.val) = g x := by
  classical
  rw [coeff_sum,sum_eq_single_of_mem x hx]
  · rw [atOrder,ite_eq_left h,coeff_smul,coeff_monomial,ite_eq_left rfl,smul_eq_mul,mul_one]
  intro y _ hy
  have hne : signature y.val ≠ signature x.val := fun h => hy (signature_injective h)
  unfold atOrder
  split
  · simp [coeff_monomial,hne]
  simp

variable [CharP K 2]

theorem sumAt_initial (h : ∀ t ∈ g.support, m ≤ height t.val) :
    Initial (sumAt K n r g) m (∑ t ∈ g.support, atOrder g m t) := by
  rw [sumAt,Finsupp.linearCombination_apply,Finsupp.sum]
  refine Initial.sum fun t ht => ?_
  have hs := (tableau_initial K t).smul (g t)
  rw [atOrder]
  split
  next he => exact he ▸ hs
  next he => exact hs.lower (lt_of_le_of_ne (h t ht) (Ne.symm he))

theorem square_exponents (y : Family n K) (i : Var n) (s : Exponent n)
    (hs : ((y^2).coeff m).coeff s ≠ 0) : Even (s i) := by
  refine Pf.coeff_even (p := y^2) i ?_ hs
  intro S _ _ _ u hu
  rw [map_pow,map_pow]
  exact Pf.map_square (x := (Pf.rescale K i (1:S)).toRingHom)
    (y := (Pf.rescale K i u).toRingHom) (Pf.rescale_square i u hu) y

theorem lead_even (y : Family n K) (hg : sumAt K n r g = y^2)
    (hm : ∀ t ∈ g.support, m ≤ height t.val) {x : Tableau n r} (hx : x ∈ g.support)
    (hh : height x.val = m) : ∀ a, Even (signature x.val a) := by
  intro a
  apply square_exponents y a _ (m := m)
  rw [← hg,Pf.init_coeff (sumAt_initial hm),atOrder_coeff hx hh]
  exact Finsupp.mem_support_iff.mp hx

end
end PhaseTwo.ManuscriptLate.Minors
