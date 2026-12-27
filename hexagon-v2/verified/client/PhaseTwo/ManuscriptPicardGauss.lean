import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.ClassGroup.Basic

/-!
# A reciprocal version of Gauss's lemma

Over a normal domain a polynomial with constant coefficient one
has no new normalized factors after passing to the fraction field.
For divisibility by such a factor we can also descend a quotient
whose constant coefficient is arbitrary.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

variable {S : Type} [CommRing S]

theorem reverse_monic [Nontrivial S] {p : S[X]} (hp : p.eval 0 = 1) : p.reverse.Monic := by
  have h : p.coeff 0 = 1 := (coeff_zero_eq_eval_zero _).trans hp
  rw [Monic,reverse_leadingCoeff,trailingCoeff_eq_coeff_zero (h ▸ one_ne_zero),h]

theorem reverse_lifts {p : R[X]} :
    (p.map (algebraMap R L)).reverse = p.reverse.map (algebraMap R L) := by
  rw [reverse,natDegree_map_eq_of_injective (IsFractionRing.injective R L),reflect_map]
  rfl

variable [IsDomain R] [IsIntegrallyClosed R]

theorem normalized_factor {p : R[X]} {d : L[X]} (hp : p.eval 0 = 1)
    (hd : d.eval 0 = 1) (h : d ∣ p.map (algebraMap R L)) :
    ∃ q : R[X], q.map (algebraMap R L) = d := by
  have hdiv : d.reverse ∣ p.reverse.map (algebraMap R L) := by
    obtain ⟨g,hg⟩ := h
    rw [← reverse_lifts,hg,reverse_mul_of_domain]
    exact dvd_mul_right _ _
  obtain ⟨q,hq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd L (reverse_monic hp) hdiv
  rw [(reverse_monic hd).leadingCoeff,C_1,mul_one] at hq
  refine ⟨q.reflect d.natDegree,?_⟩
  rw [← reflect_map,hq,reverse,reflect_reflect]

omit [IsFractionRing R L] [IsDomain R] [IsIntegrallyClosed R] in
theorem eval_zero_map {p : R[X]} :
    (p.map (algebraMap R L)).eval 0 = algebraMap R L (p.eval 0) := by
  rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero]

omit [IsFractionRing R L] [IsDomain R] [IsIntegrallyClosed R] in
theorem eval_one_map {p : R[X]} :
    (p.map (algebraMap R L)).eval 1 = algebraMap R L (p.eval 1) := by
  rw [eval_map,eval₂_at_one]

theorem quotient_factor {p q : R[X]} {d g : L[X]}
    (hp : p.eval 0 = 1) (hd : d.eval 0 = 1)
    (hp' : p.map (algebraMap R L) = d*g) (h : d ∣ q.map (algebraMap R L)) :
    ∃ r : R[X], q.map (algebraMap R L) = d * r.map (algebraMap R L) := by
  obtain ⟨z,hz⟩ := h
  have hg : g.eval 0 = 1 := by
    have e := congrArg (eval 0) hp'
    rwa [eval_zero_map,hp,map_one,eval_mul,hd,one_mul,eq_comm] at e
  obtain ⟨b,hb⟩ := normalized_factor hp hg (hp' ▸ dvd_mul_left _ _)
  let l := C (1-q.eval 0)
  let r := q + l*p
  have hr : r.eval 0 = 1 := by
    rw [show r = _ from rfl,eval_add,eval_mul,hp,mul_one,eval_C,add_sub_cancel]
  let z' := z + l.map (algebraMap R L) * g
  have he : r.map (algebraMap R L) = d*z' := by
    dsimp only [r,z']
    rw [Polynomial.map_add,Polynomial.map_mul,hz,hp']
    ring
  have hz' : z'.eval 0 = 1 := by
    have e := congrArg (eval 0) he
    rwa [eval_zero_map,hr,map_one,eval_mul,hd,one_mul,eq_comm] at e
  obtain ⟨y,hy⟩ := normalized_factor hr hz' (he ▸ dvd_mul_left _ _)
  refine ⟨y-l*b,?_⟩
  rw [Polynomial.map_sub,Polynomial.map_mul,hy,hb]
  dsimp only [z']
  rw [add_sub_cancel_right,hz]

end PhaseTwo.ManuscriptPicard
