import PhaseTwo.ManuscriptLateRootInitial

/-! # Proposition 12.1, lifting a square root at one order

Use the minor with the paired columns, whose square has the prescribed
initial monomial. The error has strictly higher order and satisfies
the original degree bound after straightening.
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
variable {d m : ℕ} {g : Tableau n r →₀ K} [CharP K 2] [IsAlgClosed K]
open MvPolynomial

theorem lift_term (y : Family n K) (hg : sumAt K n r g = y^2)
    (hm : ∀ t ∈ g.support, m ≤ height t.val) (hb : BoundedAt d g)
    (x : Tableau n r) (hx : x ∈ g.support) :
    ∃ z ∈ (frameMap K n r).range, z^2 ∈ capped K n r d ∧ Initial (z^2) m (atOrder g m x) := by
  rw [atOrder]
  by_cases h : height x.val = m
  case neg =>
    rw [ite_eq_right h]
    exact ⟨0,zero_mem _,by rw [zero_pow (by decide : 2 ≠ 0)]; exact (capped K n r d).zero_mem,
      by rw [zero_pow (by decide : 2 ≠ 0)]; exact Initial.zero _⟩
  rw [ite_eq_left h,← h]
  obtain ⟨t,hd,ht,he⟩ := root_tableau x (lead_even y hg hm hx h)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (g x) (by decide : 0 < 2)
  let z := productAt (witness K n r) t
  refine ⟨c • z,(frameMap K n r).range.toSubmodule.smul_mem c ⟨_,frame_product K t⟩,?_,?_⟩
  · rw [smul_pow,hc]
    apply (capped K n r d).smul_mem
    rw [pow_two]
    change value _ t.val * value _ t.val ∈ _
    rw [← value_append]
    apply value_capped K ((legal_append _ _).mpr ⟨t.property.legal,t.property.legal⟩)
    rw [degree_append,← hd]
    exact hb x (Finsupp.mem_support_iff.mp hx)
  rw [smul_pow,hc,pow_two,ht,he]
  have hp := (tableau_initial K t).mul (tableau_initial K t)
  rw [monomial_mul_monomial,one_mul] at hp
  exact hp.smul _

theorem lift_sum (y : Family n K) (hg : sumAt K n r g = y^2)
    (hm : ∀ t ∈ g.support, m ≤ height t.val) (hb : BoundedAt d g) :
    ∃ z ∈ (frameMap K n r).range, z^2 ∈ capped K n r d ∧
      ∀ j < m+1, ((y+z)^2).coeff j = 0 := by
  classical
  choose! u hu hv hi using lift_term y hg hm hb
  let z := ∑ t ∈ g.support, u t
  have hz : z^2 = ∑ t ∈ g.support, (u t)^2 :=
    map_sum (frobenius (Family n K) 2) u _
  refine ⟨z,(frameMap K n r).range.sum_mem hu,?_,?_⟩
  · rw [hz]
    exact (capped K n r d).sum_mem hv
  have h := (sumAt_initial hm).add (Initial.sum hi)
  rw [CharTwo.add_self_eq_zero,hg,← hz,← CharTwo.add_sq] at h
  exact h.next

end
end PhaseTwo.ManuscriptLate.Minors
